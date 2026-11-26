import SquareIce.Probability.QuenchedJ1TerminalCovariance
import SquareIce.Probability.PhysicalSecondMomentEnvelope

/-!
# Covariance from corrected-terminal `L²` control

The terminal fourth-moment/trace route is sufficient but is not the argument
used in Step 8 of the manuscript.  This file implements that second-moment
route.  If corrected terminal products converge and the actual
corrector-plus-drift residual tends to zero in normalized `L²`, then all three
residual terms in the expanded walk covariance tend to zero.  No terminal
fourth-moment bound, product-UI premise, or quenched `J₁` limit is used.

The remaining inputs are second-moment statements on the actual annealed
square-ice sample.  In particular this is not a proof of the physical
corrected-bracket limit, residual smallness, `qip`, or `MainMomentStatement`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

/-- If one normalized second moment vanishes and the other has a finite limit,
Cauchy--Schwarz makes the corresponding mixed integral vanish.  Both factors
are retained; no fourth moment is involved. -/
private theorem tendsto_integral_mul_zero_of_L2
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

/-- Second-moment covariance is continuous under an `L²` approximation.
Compared with a UI argument, the only uniform control required of the
corrected variables is their second moment, already contained in `hmn`. -/
private theorem tendsto_integral_add_mul_add_of_L2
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
  have hmf := tendsto_integral_mul_zero_of_L2 hm hf hm2 hf2
  have hne := tendsto_integral_mul_zero_of_L2 hn he hn2 he2
  have hef := tendsto_integral_mul_zero_of_L2 he hf he2 hf2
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

/-- A single real coordinate of the literal annealed scaled terminal walker. -/
def annealedTerminalCoordinate (sbar : ℝ → ℝ) (U T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  planarCoordinate i (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z) true)

@[simp] theorem annealedTerminalCross_eq_coordinate_mul
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedTerminalCross sbar U T i j z =
      annealedTerminalCoordinate sbar U T i z *
        annealedTerminalCoordinate sbar U T j z := rfl

/-- Real, normalized terminal coordinate of the actual continuous corrected
process on the same annealed clock/environment/choice sample. -/
noncomputable def annealedCorrectedTerminalCoordinate
    (F : BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  (paperSpatialScale sbar T)⁻¹ *
    (continuousCorrectedProcess (realizedJumpClock z.1) i F z.2.1 0 z.2.2
      (T : ℝ)).re

/-- The actual normalized residual between the walk and its corrected process.
Its pathwise corrector-plus-drift formula is proved separately below. -/
noncomputable def annealedTerminalL2Residual
    (F : BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  annealedTerminalCoordinate sbar 1 T i z -
    annealedCorrectedTerminalCoordinate F sbar T i z

@[simp] theorem corrected_add_terminalL2Residual
    (F : BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedCorrectedTerminalCoordinate F sbar T i z +
      annealedTerminalL2Residual F sbar T i z =
        annealedTerminalCoordinate sbar 1 T i z := by
  unfold annealedTerminalL2Residual
  ring

private lemma annealedTerminalCoordinate_one_eq_displacement
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedTerminalCoordinate sbar 1 T i z =
      (paperSpatialScale sbar T)⁻¹ *
        (Environment.Torus.displacementCoordinate i
          (displacement 0 z.2.2 (realizedCount z.1 T)) : ℝ) := by
  have hs : 0 ≤ (T : ℝ) * ((1 : ℝ≥0) : ℝ) := mul_nonneg T.2 zero_le_one
  have hreal : Real.toNNReal ((T : ℝ) * ((1 : ℝ≥0) : ℝ)) = T * 1 := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ hs
  simp only [annealedTerminalCoordinate, scaledSquareIceEvaluation_apply,
    startEndTime_true]
  rw [scaledSquareIcePath_end_of_ne_zero hT]
  change planarCoordinate i ((paperSpatialScale sbar T)⁻¹ •
    SquareIce.euclideanEmbed (quenchedContinuousPath 0
      (dropAnnealedEnvironment z) ((T : ℝ) * ((1 : ℝ≥0) : ℝ)))) = _
  rw [quenchedContinuousPath_eq_walkState_realizedCount_of_nonneg 0
    (dropAnnealedEnvironment z) hs, hreal]
  fin_cases i <;>
    simp [planarCoordinate, SquareIce.euclideanEmbed, displacement,
      Environment.Torus.displacementCoordinate, dropAnnealedEnvironment]

/-- Explicit physical residual: the negative corrector increment plus the
occupied corrected-drift integral, divided by the paper spatial scale. -/
noncomputable def annealedCorrectorDriftResidual
    (F : BoundedObservable) (sbar : ℝ → ℝ) (T : ℝ≥0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  (paperSpatialScale sbar T)⁻¹ *
    (F.toFun (environmentSeen z.2.1 0 z.2.2 0) -
      F.toFun (environmentSeen z.2.1 0 z.2.2
        ((realizedJumpClock z.1).count (T : ℝ))) +
      ∫ s in (0 : ℝ)..(T : ℝ), continuousCorrectedDrift i F z.2.1 0 z.2.2
        ((realizedJumpClock z.1).count s)).re

/-- The walk-minus-corrected residual is exactly the physical corrector/drift
term.  This is pointwise, needs no good-clock hypothesis, and retains the
regular-clock fallback and both corrector endpoints. -/
theorem annealedTerminalL2Residual_eq_correctorDrift
    (F : BoundedObservable) (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedTerminalL2Residual F sbar T i z =
      annealedCorrectorDriftResidual F sbar T i z := by
  unfold annealedTerminalL2Residual annealedCorrectedTerminalCoordinate
    annealedCorrectorDriftResidual
  rw [annealedTerminalCoordinate_one_eq_displacement sbar hT i z]
  unfold continuousCorrectedProcess continuousCorrectedState
  fin_cases i <;>
    simp [latticeCoordinate, Environment.Torus.displacementCoordinate,
      ClockBridge.realizedCount] <;> ring

/-- Exact finite-time covariance expansion on the actual annealed walk.  All
three residual contributions are present, including the residual square. -/
theorem integral_annealedTerminalCross_eq_corrected_residual_expansion
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (T : ℝ≥0) (i j : Axis) :
    (∫ z, annealedTerminalCross sbar 1 T i j z ∂independentAnnealedLaw D 0) =
      (((∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
          annealedCorrectedTerminalCoordinate F sbar T j z
          ∂independentAnnealedLaw D 0) +
        (∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
          annealedTerminalL2Residual F sbar T j z ∂independentAnnealedLaw D 0)) +
        (∫ z, annealedCorrectedTerminalCoordinate F sbar T j z *
          annealedTerminalL2Residual F sbar T i z ∂independentAnnealedLaw D 0)) +
        (∫ z, annealedTerminalL2Residual F sbar T i z *
          annealedTerminalL2Residual F sbar T j z ∂independentAnnealedLaw D 0) := by
  let μ := independentAnnealedLaw D 0
  let M := fun k : Axis => fun z => annealedCorrectedTerminalCoordinate F sbar T k z
  let E := fun k : Axis => fun z => annealedTerminalL2Residual F sbar T k z
  have hmn := (hM T i).integrable_mul (hM T j)
  have hmf := (hM T i).integrable_mul (hE T j)
  have hne := (hM T j).integrable_mul (hE T i)
  have hef := (hE T i).integrable_mul (hE T j)
  change Integrable (fun z => M i z * M j z) μ at hmn
  change Integrable (fun z => M i z * E j z) μ at hmf
  change Integrable (fun z => M j z * E i z) μ at hne
  change Integrable (fun z => E i z * E j z) μ at hef
  change (∫ z, annealedTerminalCoordinate sbar 1 T i z *
    annealedTerminalCoordinate sbar 1 T j z ∂μ) = _
  calc
    (∫ z, annealedTerminalCoordinate sbar 1 T i z *
        annealedTerminalCoordinate sbar 1 T j z ∂μ) =
        ∫ z, (M i z * M j z + M i z * E j z) +
          (M j z * E i z) + (E i z * E j z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← corrected_add_terminalL2Residual F sbar T i z,
        ← corrected_add_terminalL2Residual F sbar T j z]
      change (M i z + E i z) * (M j z + E j z) = _
      ring
    _ = _ := by
      rw [integral_add
        (f := fun z => M i z * M j z + M i z * E j z + M j z * E i z)
        (g := fun z => E i z * E j z) ((hmn.add hmf).add hne) hef,
        integral_add (f := fun z => M i z * M j z + M i z * E j z)
          (g := fun z => M j z * E i z) (hmn.add hmf) hne,
        integral_add (f := fun z => M i z * M j z)
          (g := fun z => M i z * E j z) hmn hmf]

/-- Explicit finite-`T` residual budget.  If the corrected diagonal second
moments stay bounded and both residual second moments tend to zero, every
term on the right tends to zero.  At paper scaling the residual second
moments are exactly the corrector/drift second moments divided by `a_T²`. -/
theorem abs_integral_terminalCross_sub_corrected_le_L2_budget
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (T : ℝ≥0) (i j : Axis) :
    |(∫ z, annealedTerminalCross sbar 1 T i j z ∂independentAnnealedLaw D 0) -
      (∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
        annealedCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0)| ≤
      (Real.sqrt (∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
          ∂independentAnnealedLaw D 0) *
        Real.sqrt (∫ z, (annealedTerminalL2Residual F sbar T j z) ^ 2
          ∂independentAnnealedLaw D 0) +
       Real.sqrt (∫ z, (annealedCorrectedTerminalCoordinate F sbar T j z) ^ 2
          ∂independentAnnealedLaw D 0) *
        Real.sqrt (∫ z, (annealedTerminalL2Residual F sbar T i z) ^ 2
          ∂independentAnnealedLaw D 0)) +
       Real.sqrt (∫ z, (annealedTerminalL2Residual F sbar T i z) ^ 2
          ∂independentAnnealedLaw D 0) *
        Real.sqrt (∫ z, (annealedTerminalL2Residual F sbar T j z) ^ 2
          ∂independentAnnealedLaw D 0) := by
  let μ := independentAnnealedLaw D 0
  have hcs (m e : (RateTwoClockSpace × (Environment × (ℕ → Choice))) → ℝ)
      (hm : MemLp m 2 μ) (he : MemLp e 2 μ) :
      |∫ z, m z * e z ∂μ| ≤
        Real.sqrt (∫ z, (m z) ^ 2 ∂μ) * Real.sqrt (∫ z, (e z) ^ 2 ∂μ) := by
    apply InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
      ((memLp_two_iff_integrable_sq hm.1).mp hm)
      ((memLp_two_iff_integrable_sq he.1).mp he)
    · exact ae_of_all _ (fun z => sq_nonneg (m z))
    · exact ae_of_all _ (fun z => sq_nonneg (e z))
    · filter_upwards with z
      simp [Real.sqrt_sq_eq_abs, abs_mul]
  rw [integral_annealedTerminalCross_eq_corrected_residual_expansion
    D sbar F hM hE T i j]
  have h1 := hcs _ _ (hM T i) (hE T j)
  have h2 := hcs _ _ (hM T j) (hE T i)
  have h3 := hcs _ _ (hE T i) (hE T j)
  calc
    |(((∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
          annealedCorrectedTerminalCoordinate F sbar T j z ∂μ) +
        (∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
          annealedTerminalL2Residual F sbar T j z ∂μ)) +
        (∫ z, annealedCorrectedTerminalCoordinate F sbar T j z *
          annealedTerminalL2Residual F sbar T i z ∂μ)) +
        (∫ z, annealedTerminalL2Residual F sbar T i z *
          annealedTerminalL2Residual F sbar T j z ∂μ) -
      (∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
        annealedCorrectedTerminalCoordinate F sbar T j z ∂μ)| =
      |((∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
          annealedTerminalL2Residual F sbar T j z ∂μ) +
        (∫ z, annealedCorrectedTerminalCoordinate F sbar T j z *
          annealedTerminalL2Residual F sbar T i z ∂μ)) +
        (∫ z, annealedTerminalL2Residual F sbar T i z *
          annealedTerminalL2Residual F sbar T j z ∂μ)| := by ring_nf
    _ ≤ _ := by
      calc
        _ ≤ |(∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
              annealedTerminalL2Residual F sbar T j z ∂μ) +
            (∫ z, annealedCorrectedTerminalCoordinate F sbar T j z *
              annealedTerminalL2Residual F sbar T i z ∂μ)| +
            |(∫ z, annealedTerminalL2Residual F sbar T i z *
              annealedTerminalL2Residual F sbar T j z ∂μ)| := abs_add_le _ _
        _ ≤ (|(∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
              annealedTerminalL2Residual F sbar T j z ∂μ)| +
            |(∫ z, annealedCorrectedTerminalCoordinate F sbar T j z *
              annealedTerminalL2Residual F sbar T i z ∂μ)|) +
            |(∫ z, annealedTerminalL2Residual F sbar T i z *
              annealedTerminalL2Residual F sbar T j z ∂μ)| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add h1 h2) h3

/-- **Corrected-terminal `L²` approximation controls every literal terminal
product expectation.**  The corrected second moments are supplied by `hcov`;
the residual hypothesis is only normalized `L²` vanishing, separately in each
coordinate. -/
theorem tendsto_integral_annealedTerminalCross_of_corrected_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hcov : ∀ (i j : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
        annealedCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedTerminalL2Residual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0))
    (i j : Axis) :
    Tendsto (fun T : ℝ≥0 => ∫ z, annealedTerminalCross sbar 1 T i j z
      ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)) := by
  have hm2 : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1) := by
    simpa [pow_two] using hcov i i
  have hn2 : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T j z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1) := by
    simpa [pow_two] using hcov j j
  have h := tendsto_integral_add_mul_add_of_L2
    (μ := independentAnnealedLaw D 0)
    (m := fun T z => annealedCorrectedTerminalCoordinate F sbar T i z)
    (n := fun T z => annealedCorrectedTerminalCoordinate F sbar T j z)
    (e := fun T z => annealedTerminalL2Residual F sbar T i z)
    (f := fun T z => annealedTerminalL2Residual F sbar T j z)
    (L := if i = j then (1 : ℝ) else 0) (A := 1) (B := 1)
    (fun T => hM T i) (fun T => hM T j) (fun T => hE T i) (fun T => hE T j)
    (hcov i j) hm2 hn2 (hres i) (hres j)
  change Tendsto (fun T : ℝ≥0 =>
    ∫ z, annealedTerminalCoordinate sbar 1 T i z *
      annealedTerminalCoordinate sbar 1 T j z ∂independentAnnealedLaw D 0)
    atTop (𝓝 (if i = j then (1 : ℝ) else 0))
  simpa only [corrected_add_terminalL2Residual] using h

private theorem corrected_covariance_limit_of_diagonal_polarization
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hdiag : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1))
    (hplus : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T 0 z +
        annealedCorrectedTerminalCoordinate F sbar T 1 z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 2)) :
    ∀ (i j : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
        annealedCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)) := by
  let μ := independentAnnealedLaw D 0
  let M := fun (T : ℝ≥0) (i : Axis) => fun z =>
    annealedCorrectedTerminalCoordinate F sbar T i z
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
          (∫ z, (M T 1 z) ^ 2 ∂μ) := by rw [integral_add h0 (h01.const_mul 2), integral_const_mul]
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

/-- **Literal covariance from second-moment corrector removal.**  This proves
`NormalizedIdentityCovariance` without the Wave 97 diagonal fourth-moment
trace budget and without assuming quenched `J₁` convergence.  The remaining
`hcov` and `hres` inputs are exactly the manuscript's corrected-bracket limit
and normalized corrector/drift `L²` estimate on the actual annealed law. -/
theorem normalizedIdentityCovariance_of_corrected_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hcov : ∀ (i j : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, annealedCorrectedTerminalCoordinate F sbar T i z *
        annealedCorrectedTerminalCoordinate F sbar T j z
        ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (1 : ℝ) else 0)))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedTerminalL2Residual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0)) :
    NormalizedIdentityCovariance D sbar 0 := by
  intro i j
  have hterm := tendsto_integral_annealedTerminalCross_of_corrected_L2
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

/-- **Polarized second-moment form of the literal covariance reduction.**  As
in Step 8 of the paper, only the two corrected axis moments and the corrected
`e₁+e₂` moment are required.  Their limits determine both off-diagonal limits;
the actual residual still has only an `L²`-vanishing hypothesis. -/
theorem normalizedIdentityCovariance_of_corrected_polarized_L2
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (hM : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis),
      MemLp (fun z => annealedTerminalL2Residual F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (hdiag : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1))
    (hplus : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T 0 z +
        annealedCorrectedTerminalCoordinate F sbar T 1 z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 2))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedTerminalL2Residual F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0)) :
    NormalizedIdentityCovariance D sbar 0 := by
  apply normalizedIdentityCovariance_of_corrected_L2 D sbar F hM hE
  · exact corrected_covariance_limit_of_diagonal_polarization D sbar F hM hdiag hplus
  · exact hres

end
end SquareIce.FullPlaneWalk.QuenchedJ1
