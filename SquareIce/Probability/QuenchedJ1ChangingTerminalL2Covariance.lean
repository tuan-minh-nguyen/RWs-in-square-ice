/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.QuenchedJ1TerminalL2Covariance

/-!
# Covariance from a changing corrected-terminal `L²` approximation

The corrector used by the changing-cell argument depends on the terminal
scale.  This module therefore replaces the single fixed bounded observable
used by `normalizedIdentityCovariance_of_corrected_L2` by a genuine family
`F : ℝ≥0 → BoundedObservable`.  At each `T`, the same continuous corrected
process uses `F T`, and the annealed residual retains both corrector endpoints
and the complete occupied-drift integral under `paperSpatialScale sbar T`.

The theorem is a second-moment limit theorem, not a statistical proof of its
inputs.  Corrected second moments and normalized residual second moments
remain explicit hypotheses on the actual independent annealed law.  No fixed
corrector, terminal fourth moment, product-UI premise, quenched `J₁` limit,
`qip`, or `MainMomentStatement` is supplied here.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

/-- Real part of the actual continuous corrected process, with the bounded
observable allowed to change at every terminal time.  The raw walker and its
normalization are the same as in the fixed-corrector theorem. -/
noncomputable def annealedChangingCorrectedTerminalCoordinate
    (F : ℝ≥0 → BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  annealedCorrectedTerminalCoordinate (F T) sbar T i z

/-- Actual walk-minus-corrected residual for the changing observable family. -/
noncomputable def annealedChangingTerminalL2Residual
    (F : ℝ≥0 → BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  annealedTerminalL2Residual (F T) sbar T i z

/-- Explicit changing-corrector increment plus occupied-drift residual. -/
noncomputable def annealedChangingCorrectorDriftResidual
    (F : ℝ≥0 → BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  annealedCorrectorDriftResidual (F T) sbar T i z

@[simp] theorem changingCorrected_add_terminalL2Residual
    (F : ℝ≥0 → BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedChangingCorrectedTerminalCoordinate F sbar T i z +
      annealedChangingTerminalL2Residual F sbar T i z =
        annealedTerminalCoordinate sbar 1 T i z := by
  exact corrected_add_terminalL2Residual (F T) sbar T i z

/-- The changing residual is still exactly the physical corrector/drift term.
Changing the observable at `T` does not discard its initial value, its terminal
value, or the unfinished drift in the continuous-time process. -/
theorem annealedChangingTerminalL2Residual_eq_correctorDrift
    (F : ℝ≥0 → BoundedObservable) (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0)
    (i : Axis) (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedChangingTerminalL2Residual F sbar T i z =
      annealedChangingCorrectorDriftResidual F sbar T i z := by
  exact annealedTerminalL2Residual_eq_correctorDrift (F T) sbar hT i z

/-- Cauchy--Schwarz removes a mixed product when one second moment vanishes
and the other has a finite limit. -/
private theorem changing_tendsto_integral_mul_zero_of_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m e : ℝ≥0 → Ω → ℝ} {A : ℝ}
    (hm : ∀ T, MemLp (m T) 2 μ) (he : ∀ T, MemLp (e T) 2 μ)
    (hm2 : Tendsto (fun T => ∫ ω, (m T ω) ^ 2 ∂μ) atTop (𝓝 A))
    (he2 : Tendsto (fun T => ∫ ω, (e T ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ ω, m T ω * e T ω ∂μ) atTop (𝓝 0) := by
  have hcs (T : ℝ≥0) :
      |∫ ω, m T ω * e T ω ∂μ| ≤
        Real.sqrt (∫ ω, (m T ω) ^ 2 ∂μ) *
          Real.sqrt (∫ ω, (e T ω) ^ 2 ∂μ) := by
    apply InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
      ((memLp_two_iff_integrable_sq (hm T).1).mp (hm T))
      ((memLp_two_iff_integrable_sq (he T).1).mp (he T))
    · exact ae_of_all _ (fun ω => sq_nonneg (m T ω))
    · exact ae_of_all _ (fun ω => sq_nonneg (e T ω))
    · filter_upwards with ω
      simp [Real.sqrt_sq_eq_abs, abs_mul]
  have hmajor : Tendsto (fun T =>
      Real.sqrt (∫ ω, (m T ω) ^ 2 ∂μ) *
        Real.sqrt (∫ ω, (e T ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa using hm2.sqrt.mul he2.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun T =>
    Real.sqrt (∫ ω, (m T ω) ^ 2 ∂μ) *
      Real.sqrt (∫ ω, (e T ω) ^ 2 ∂μ))
  · filter_upwards with T
    exact norm_nonneg _
  · filter_upwards with T
    exact hcs T
  · exact hmajor

/-- `L²` approximation is continuous for terminal second products.  In
particular, no uniform-integrability hypothesis on products is needed. -/
private theorem changing_tendsto_integral_add_mul_add_of_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n e f : ℝ≥0 → Ω → ℝ} {L A B : ℝ}
    (hm : ∀ T, MemLp (m T) 2 μ) (hn : ∀ T, MemLp (n T) 2 μ)
    (he : ∀ T, MemLp (e T) 2 μ) (hf : ∀ T, MemLp (f T) 2 μ)
    (hmn : Tendsto (fun T => ∫ ω, m T ω * n T ω ∂μ) atTop (𝓝 L))
    (hm2 : Tendsto (fun T => ∫ ω, (m T ω) ^ 2 ∂μ) atTop (𝓝 A))
    (hn2 : Tendsto (fun T => ∫ ω, (n T ω) ^ 2 ∂μ) atTop (𝓝 B))
    (he2 : Tendsto (fun T => ∫ ω, (e T ω) ^ 2 ∂μ) atTop (𝓝 0))
    (hf2 : Tendsto (fun T => ∫ ω, (f T ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun T => ∫ ω, (m T ω + e T ω) * (n T ω + f T ω) ∂μ)
      atTop (𝓝 L) := by
  have hmf := changing_tendsto_integral_mul_zero_of_L2 hm hf hm2 hf2
  have hne := changing_tendsto_integral_mul_zero_of_L2 hn he hn2 he2
  have hef := changing_tendsto_integral_mul_zero_of_L2 he hf he2 hf2
  have hlim := (hmn.add hmf).add hne |>.add hef
  have heq : (fun T => ∫ ω, (m T ω + e T ω) * (n T ω + f T ω) ∂μ) =
      (fun T => ((∫ ω, m T ω * n T ω ∂μ) + (∫ ω, m T ω * f T ω ∂μ)) +
        (∫ ω, n T ω * e T ω ∂μ) + (∫ ω, e T ω * f T ω ∂μ)) := by
    funext T
    have hmn' := (hm T).integrable_mul (hn T)
    have hmf' := (hm T).integrable_mul (hf T)
    have hne' := (hn T).integrable_mul (he T)
    have hef' := (he T).integrable_mul (hf T)
    change Integrable (fun ω => m T ω * n T ω) μ at hmn'
    change Integrable (fun ω => m T ω * f T ω) μ at hmf'
    change Integrable (fun ω => n T ω * e T ω) μ at hne'
    change Integrable (fun ω => e T ω * f T ω) μ at hef'
    calc
      (∫ ω, (m T ω + e T ω) * (n T ω + f T ω) ∂μ) =
          ∫ ω, (m T ω * n T ω + m T ω * f T ω) +
            (n T ω * e T ω) + (e T ω * f T ω) ∂μ := by
              apply integral_congr_ae
              filter_upwards with ω
              ring
      _ = _ := by
        rw [integral_add
          (f := fun ω => m T ω * n T ω + m T ω * f T ω + n T ω * e T ω)
          (g := fun ω => e T ω * f T ω) ((hmn'.add hmf').add hne') hef',
          integral_add (f := fun ω => m T ω * n T ω + m T ω * f T ω)
            (g := fun ω => n T ω * e T ω) (hmn'.add hmf') hne',
          integral_add (f := fun ω => m T ω * n T ω)
            (g := fun ω => m T ω * f T ω) hmn' hmf']
  rw [heq]
  simpa using hlim

/-- Corrected-terminal `L²` approximation with a genuinely changing corrector
controls every literal annealed terminal product. -/
theorem tendsto_integral_annealedTerminalCross_of_changing_corrected_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : ℝ≥0 → BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hcov : ∀ (i j : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, annealedChangingCorrectedTerminalCoordinate F sbar T i z *
        annealedChangingCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingTerminalL2Residual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0))
    (i j : Axis) :
    Tendsto (fun T : ℝ≥0 => ∫ z, annealedTerminalCross sbar 1 T i j z
      ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)) := by
  have hm2 : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1) := by
    simpa [pow_two] using hcov i i
  have hn2 : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T j z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1) := by
    simpa [pow_two] using hcov j j
  have h := changing_tendsto_integral_add_mul_add_of_L2
    (μ := independentAnnealedLaw D 0)
    (m := fun T z => annealedChangingCorrectedTerminalCoordinate F sbar T i z)
    (n := fun T z => annealedChangingCorrectedTerminalCoordinate F sbar T j z)
    (e := fun T z => annealedChangingTerminalL2Residual F sbar T i z)
    (f := fun T z => annealedChangingTerminalL2Residual F sbar T j z)
    (L := if i = j then (1 : ℝ) else 0) (A := 1) (B := 1)
    (fun T => hM T i) (fun T => hM T j) (fun T => hE T i) (fun T => hE T j)
    (hcov i j) hm2 hn2 (hres i) (hres j)
  change Tendsto (fun T : ℝ≥0 =>
    ∫ z, annealedTerminalCoordinate sbar 1 T i z *
      annealedTerminalCoordinate sbar 1 T j z ∂independentAnnealedLaw D 0)
    atTop (𝓝 (if i = j then (1 : ℝ) else 0))
  simpa only [annealedChangingCorrectedTerminalCoordinate,
    annealedChangingTerminalL2Residual, corrected_add_terminalL2Residual] using h

/-- Literal normalized identity covariance from second-moment removal of a
changing augmented corrector family.  All corrected and residual statistics
are evaluated at the same `F T`, on the same annealed square-ice sample and at
the same physical normalization. -/
theorem normalizedIdentityCovariance_of_changing_corrected_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : ℝ≥0 → BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hcov : ∀ (i j : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, annealedChangingCorrectedTerminalCoordinate F sbar T i z *
        annealedChangingCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingTerminalL2Residual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0)) :
    NormalizedIdentityCovariance D sbar 0 := by
  intro i j
  have hterm := tendsto_integral_annealedTerminalCross_of_changing_corrected_L2
    D sbar F hM hE hcov hres i j
  have heq : (fun T : ℝ≥0 =>
      normalizedFullPlaneAnnealedSecondMomentEntry D 0
        (paperSpatialScale sbar T) (T : ℝ) i j) =ᶠ[atTop]
      (fun T => ∫ z, annealedTerminalCross sbar 1 T i j z
        ∂independentAnnealedLaw D 0) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    exact (integral_annealedTerminalCross_one_eq_normalized D sbar
      (pos_iff_ne_zero.mp hT) i j).symm
  simpa using hterm.congr' heq.symm

/-- Polarization reduces the changing corrected-covariance input to the two
axis second moments and the `e₁ + e₂` second moment. -/
private theorem changing_corrected_covariance_limit_of_diagonal_polarization
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : ℝ≥0 → BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hdiag : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1))
    (hplus : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T 0 z +
        annealedChangingCorrectedTerminalCoordinate F sbar T 1 z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 2)) :
    ∀ (i j : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, annealedChangingCorrectedTerminalCoordinate F sbar T i z *
        annealedChangingCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)) := by
  let μ := independentAnnealedLaw D 0
  let M := fun (T : ℝ≥0) (i : Axis) => fun z =>
    annealedChangingCorrectedTerminalCoordinate F sbar T i z
  have hexpand (T : ℝ≥0) :
      (∫ z, (M T 0 z + M T 1 z) ^ 2 ∂μ) =
        (∫ z, (M T 0 z) ^ 2 ∂μ) + 2 * (∫ z, M T 0 z * M T 1 z ∂μ) +
          (∫ z, (M T 1 z) ^ 2 ∂μ) := by
    have h0 := (memLp_two_iff_integrable_sq (hM T 0).1).mp (hM T 0)
    have h1 := (memLp_two_iff_integrable_sq (hM T 1).1).mp (hM T 1)
    have h01 := (hM T 0).integrable_mul (hM T 1)
    change Integrable (fun z => M T 0 z * M T 1 z) μ at h01
    calc
      (∫ z, (M T 0 z + M T 1 z) ^ 2 ∂μ) =
          ∫ z, ((M T 0 z) ^ 2 + 2 * (M T 0 z * M T 1 z)) + (M T 1 z) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = (∫ z, (M T 0 z) ^ 2 + 2 * (M T 0 z * M T 1 z) ∂μ) +
          (∫ z, (M T 1 z) ^ 2 ∂μ) :=
        integral_add (h0.add (h01.const_mul 2)) h1
      _ = ((∫ z, (M T 0 z) ^ 2 ∂μ) + 2 * (∫ z, M T 0 z * M T 1 z ∂μ)) +
          (∫ z, (M T 1 z) ^ 2 ∂μ) := by
        rw [integral_add h0 (h01.const_mul 2), integral_const_mul]
  have hp : Tendsto (fun T : ℝ≥0 => ∫ z, (M T 0 z + M T 1 z) ^ 2 ∂μ)
      atTop (𝓝 2) := hplus
  have hd (i : Axis) : Tendsto (fun T : ℝ≥0 => ∫ z, (M T i z) ^ 2 ∂μ)
      atTop (𝓝 1) := hdiag i
  have hcomb := (hp.sub (hd 0)).sub (hd 1)
  simp_rw [hexpand] at hcomb
  have hmixed2 : Tendsto (fun T : ℝ≥0 => 2 * (∫ z, M T 0 z * M T 1 z ∂μ))
      atTop (𝓝 0) := by
    convert hcomb using 1 <;> ring_nf
  have hmixed01 : Tendsto (fun T : ℝ≥0 => ∫ z, M T 0 z * M T 1 z ∂μ)
      atTop (𝓝 0) := by
    have h := hmixed2.const_mul (1 / 2 : ℝ)
    convert h using 1 <;> ring_nf
  have hmixed10 : Tendsto (fun T : ℝ≥0 => ∫ z, M T 1 z * M T 0 z ∂μ)
      atTop (𝓝 0) := by
    have heq : (fun T : ℝ≥0 => ∫ z, M T 1 z * M T 0 z ∂μ) =
        (fun T => ∫ z, M T 0 z * M T 1 z ∂μ) := by
      funext T
      apply integral_congr_ae
      filter_upwards with z
      ring
    rw [heq]
    exact hmixed01
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [pow_two] using hd 0
  · exact hmixed01
  · exact hmixed10
  · simpa [pow_two] using hd 1

/-- Polarized second-moment corrector removal for the actual changing field.
The residual is still the full walk-minus-corrected discrepancy; only the two
axis limits and their diagonal sum determine the corrected mixed entries. -/
theorem normalizedIdentityCovariance_of_changing_corrected_polarized_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : ℝ≥0 → BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hdiag : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1))
    (hplus : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T 0 z +
        annealedChangingCorrectedTerminalCoordinate F sbar T 1 z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 2))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingTerminalL2Residual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0)) :
    NormalizedIdentityCovariance D sbar 0 := by
  apply normalizedIdentityCovariance_of_changing_corrected_L2 D sbar F hM hE
  · exact changing_corrected_covariance_limit_of_diagonal_polarization
      D sbar F hM hdiag hplus
  · exact hres

/-- Explicit-corrector/drift form of the polarized changing-terminal theorem.
Only positive terminal times are relevant to the limit.  On those times the
proved residual identity transports an `L²` limit for the physical
corrector/drift expression to the walk-minus-corrected residual itself. -/
theorem normalizedIdentityCovariance_of_changing_correctorDrift_polarized_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : ℝ≥0 → BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedChangingTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hdiag : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1))
    (hplus : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate F sbar T 0 z +
        annealedChangingCorrectedTerminalCoordinate F sbar T 1 z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 2))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectorDriftResidual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0)) :
    NormalizedIdentityCovariance D sbar 0 := by
  apply normalizedIdentityCovariance_of_changing_corrected_polarized_L2
    D sbar F hM hE hdiag hplus
  intro i
  apply (hres i).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  apply integral_congr_ae
  filter_upwards with z
  rw [annealedChangingTerminalL2Residual_eq_correctorDrift
    F sbar (pos_iff_ne_zero.mp hT) i z]

end
end SquareIce.FullPlaneWalk.QuenchedJ1
