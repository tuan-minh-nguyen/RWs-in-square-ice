import SquareIce.Probability.DeterministicTimePredictableOccupation
import SquareIce.Probability.CompletedArrivalTwoTime

set_option maxHeartbeats 1600000

/-!
# Conditional defect of the physical occupied-square bracket

The completed-arrival compensated square and the centered holding defect are
both sampled at the first arrival strictly after each deterministic time.
Their difference is a real-time martingale for the completed-arrival
filtration. On the original quenched law it is almost everywhere the actual
continuous corrected square minus occupied bracket, remaining-current
occupation and the full unfinished self/cross residue.

This produces the exact conditional increment law for square minus occupied
bracket. The remaining-current occupation plus unfinished residue is the
complete compensation defect. No natural-predictability claim, cancellation
of that defect, or product-minus-occupation martingale is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket

/-- Conditional expectations preserve limits of uniformly integrable
sequences, without requiring a pathwise dominating function. This is the
`condExpL1CLM` form of the usual `tendsto_condExp_unique` argument. -/
private theorem tendsto_condExp_unique_of_uniformIntegrable
    {Ω E : Type*} {m0 m : MeasurableSpace Ω} {μ : @Measure Ω m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsFiniteMeasure μ] (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (fs gs : ℕ → Ω → E) (f g : Ω → E)
    (hfs_int : ∀ n, Integrable (fs n) μ) (hgs_int : ∀ n, Integrable (gs n) μ)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfs : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x)))
    (hgs : ∀ᵐ x ∂μ, Tendsto (fun n => gs n x) atTop (𝓝 (g x)))
    (hfs_ui : UniformIntegrable fs 1 μ) (hgs_ui : UniformIntegrable gs 1 μ)
    (hfg : ∀ n, μ[fs n | m] =ᵐ[μ] μ[gs n | m]) :
    μ[f | m] =ᵐ[μ] μ[g | m] := by
  have hnorm_fs : Tendsto (fun n => eLpNorm (fs n - f) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hfs_int n).1) (memLp_one_iff_integrable.mpr hf_int)
      hfs_ui.2.1 hfs
  have hnorm_gs : Tendsto (fun n => eLpNorm (gs n - g) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hgs_int n).1) (memLp_one_iff_integrable.mpr hg_int)
      hgs_ui.2.1 hgs
  have hLp_fs : Tendsto (fun n => (hfs_int n).toL1 (fs n)) atTop
      (𝓝 (hf_int.toL1 f)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fs
      (fun n => memLp_one_iff_integrable.mpr (hfs_int n)) f
      (memLp_one_iff_integrable.mpr hf_int)).mpr hnorm_fs
  have hLp_gs : Tendsto (fun n => (hgs_int n).toL1 (gs n)) atTop
      (𝓝 (hg_int.toL1 g)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs
      (fun n => memLp_one_iff_integrable.mpr (hgs_int n)) g
      (memLp_one_iff_integrable.mpr hg_int)).mpr hnorm_gs
  have hcond_fs : Tendsto (fun n => condExpL1 hm μ (fs n)) atTop
      (𝓝 (condExpL1 hm μ f)) := by
    simp_rw [condExpL1_eq (hfs_int _), condExpL1_eq hf_int]
    exact ((condExpL1CLM E hm μ).continuous.tendsto _).comp hLp_fs
  have hcond_gs : Tendsto (fun n => condExpL1 hm μ (gs n)) atTop
      (𝓝 (condExpL1 hm μ g)) := by
    simp_rw [condExpL1_eq (hgs_int _), condExpL1_eq hg_int]
    exact ((condExpL1CLM E hm μ).continuous.tendsto _).comp hLp_gs
  have hn_eq : ∀ n, condExpL1 hm μ (gs n) = condExpL1 hm μ (fs n) := by
    intro n
    ext1
    exact (condExp_ae_eq_condExpL1 hm (gs n)).symm.trans
      ((hfg n).symm.trans (condExp_ae_eq_condExpL1 hm (fs n)))
  refine (condExp_ae_eq_condExpL1 hm f).trans
    ((condExp_ae_eq_condExpL1 hm g).trans ?_).symm
  rw [← Lp.ext_iff]
  exact tendsto_nhds_unique_of_eventuallyEq hcond_gs hcond_fs
    (Eventually.of_forall hn_eq)


/-- Ordered unbounded optional sampling from uniform integrability of the two
naturally truncated stopped processes. Unlike the stopped-variation version,
this does not require a uniform conditional bound on `f (n+1) - f n`. -/
private theorem stoppedValue_ae_eq_condExp_of_le_unbounded_of_uniformIntegrable
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsFiniteMeasure μ]
    {f : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    [SigmaFiniteFiltration μ ℱ]
    (hf : Martingale f ℱ μ) (hτ : IsStoppingTime ℱ τ) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime ℱ σ) (_hστ : σ ≤ τ) (hτfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hτ_int : Integrable (stoppedValue f τ) μ)
    (hσ_int : Integrable (stoppedValue f σ) μ)
    (hτ_ui : UniformIntegrable
      (fun n : ℕ => stoppedValue f (fun x => min (τ x) (n : WithTop ℕ))) 1 μ)
    (hσ_ui : UniformIntegrable
      (fun n : ℕ => stoppedValue f (fun x => min (σ x) (n : WithTop ℕ))) 1 μ) :
    stoppedValue f σ =ᵐ[μ] μ[stoppedValue f τ | hσ.measurableSpace] := by
  let σn : ℕ → Ω → WithTop ℕ := fun n ω => min (σ ω) (n : WithTop ℕ)
  let τn : ℕ → Ω → WithTop ℕ := fun n ω => min (τ ω) (n : WithTop ℕ)
  have hσfin : ∀ᵐ ω ∂μ, σ ω ≠ ⊤ :=
    hτfin.mono fun ω hω => ne_top_of_le_ne_top hω (_hστ ω)
  have hσn (n : ℕ) : IsStoppingTime ℱ (σn n) := hσ.min_const n
  have hτn (n : ℕ) : IsStoppingTime ℱ (τn n) := hτ.min_const n
  have hσn_int (n : ℕ) : Integrable (stoppedValue f (σn n)) μ :=
    integrable_stoppedValue ℕ (hσn n) hf.integrable (fun _ => min_le_right _ _)
  have hτn_int (n : ℕ) : Integrable (stoppedValue f (τn n)) μ :=
    integrable_stoppedValue ℕ (hτn n) hf.integrable (fun _ => min_le_right _ _)
  have hprog := hf.stronglyAdapted.isStronglyProgressive_of_discrete
  have hbounded (n : ℕ) : stoppedValue f (σn n) =ᵐ[μ]
      μ[stoppedValue f (τn n) | hσ.measurableSpace] := by
    have h := hf.stoppedValue_min_ae_eq_condExp (hτn n) hσ
      (fun _ => min_le_right _ _)
    have hmin : (fun ω => min (σ ω) (τn n ω)) = σn n := by
      funext ω
      dsimp only [σn, τn]
      rw [← min_assoc, min_eq_left (_hστ ω)]
    rw [hmin] at h
    exact h
  have hself (n : ℕ) : μ[stoppedValue f (σn n) | hσ.measurableSpace] =
      stoppedValue f (σn n) := by
    apply condExp_of_stronglyMeasurable hσ.measurableSpace_le
    · exact (measurable_stoppedValue hprog (hσn n)).stronglyMeasurable.mono
        ((hσn n).measurableSpace_mono hσ (fun _ => min_le_left _ _))
    · exact hσn_int n
  have hstep (n : ℕ) : μ[stoppedValue f (σn n) | hσ.measurableSpace] =ᵐ[μ]
      μ[stoppedValue f (τn n) | hσ.measurableSpace] := by
    rw [hself n]
    exact hbounded n
  have hlimσ : ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue f (σn n) ω) atTop
      (𝓝 (stoppedValue f σ ω)) := by
    filter_upwards [hσfin] with ω hω
    exact tendsto_stoppedValue_min_const hω
  have hlimτ : ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue f (τn n) ω) atTop
      (𝓝 (stoppedValue f τ ω)) := by
    filter_upwards [hτfin] with ω hω
    exact tendsto_stoppedValue_min_const hω
  have hlim := tendsto_condExp_unique_of_uniformIntegrable hσ.measurableSpace_le
    (fun n => stoppedValue f (σn n)) (fun n => stoppedValue f (τn n))
    (stoppedValue f σ) (stoppedValue f τ) hσn_int hτn_int hσ_int hτ_int
    hlimσ hlimτ (by simpa only [σn] using hσ_ui) (by simpa only [τn] using hτ_ui)
    hstep
  have hselfTop : μ[stoppedValue f σ | hσ.measurableSpace] = stoppedValue f σ := by
    apply condExp_of_stronglyMeasurable hσ.measurableSpace_le
    · exact (measurable_stoppedValue hprog hσ).stronglyMeasurable
    · exact hσ_int
  rw [hselfTop] at hlim
  exact hlim


/-- The completed-arrival compensated square sampled at the first arrival
strictly after a deterministic real time. -/
noncomputable def stoppedCompletedJumpCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℝ≥0 → QuenchedSpace → ℝ := fun s =>
  completedJumpTerminalCompensatedSquare i F ω start (firstArrivalAfter (s : ℝ))

private lemma uniformIntegrable_stoppedCompletedJumpCompensatedSquare_min
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℕ} (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable
      (fun n : ℕ => stoppedValue (completedJumpCompensatedSquare i F ω start)
        (fun z => min (τ z) (n : WithTop ℕ))) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  change UniformIntegrable (fun (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) =>
    Complex.normSq (completedJumpRawProcess i F ω start
      (min (τ z) (n : WithTop ℕ)).untopA z) -
    completedJumpCumulativeBracket i F ω start
      (min (τ z) (n : WithTop ℕ)).untopA z) 1
    (dynkinQuenchedClockSkeletonLaw ω start)
  have h := uniformIntegrable_completedJumpStoppedCompensatedSquare
    i F ω start hτ hfin htail
  unfold completedJumpStoppedCompensatedSquare completedJumpStoppedRawProcess
    completedJumpStoppedBracket stoppedProcess at h
  convert h using 1
  ext n z
  rw [min_comm]
  rfl


/-- The naturally truncated compensated square is uniformly integrable at
every literal first-arrival endpoint, under the original quenched law. -/
theorem uniformIntegrable_stoppedCompletedJumpCompensatedSquare_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    UniformIntegrable
      (fun n : ℕ => stoppedValue (completedJumpCompensatedSquare i F ω start)
        (fun z => min (firstArrivalAfter (s : ℝ) z) (n : WithTop ℕ))) 1
      (independentQuenchedLaw ω start) := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact uniformIntegrable_stoppedCompletedJumpCompensatedSquare_min i F ω start
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))
    (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)

/-- Ordered first-arrival optional sampling for the actual compensated square.
The hypotheses are the same proved finiteness and summable tail used by its
terminal expectation theorem; uniform integrability supplies the two-time
upgrade. -/
theorem condExp_completedJumpCompensatedSquare_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
    (independentQuenchedLaw ω start)[
      stoppedValue (completedJumpCompensatedSquare i F ω start)
        (firstArrivalAfter (t : ℝ)) | hσ.measurableSpace] =ᵐ[
      independentQuenchedLaw ω start]
      stoppedValue (completedJumpCompensatedSquare i F ω start)
        (firstArrivalAfter (s : ℝ)) := by
  dsimp only
  rw [independentQuenchedLaw_eq_dynkin]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hτ := isStoppingTime_firstArrivalAfter (s := (t : ℝ)) (by positivity)
  have hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have hτint : Integrable (stoppedValue (completedJumpCompensatedSquare i F ω start)
      (firstArrivalAfter (t : ℝ))) P := by
    exact integrable_completedJumpTerminalCompensatedSquare i F ω start hτ
      (firstArrivalAfter_ne_top_ae ω start t) (summable_tail_firstArrivalAfter ω start t)
  have hσint : Integrable (stoppedValue (completedJumpCompensatedSquare i F ω start)
      (firstArrivalAfter (s : ℝ))) P := by
    exact integrable_completedJumpTerminalCompensatedSquare i F ω start hσ
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hmain := stoppedValue_ae_eq_condExp_of_le_unbounded_of_uniformIntegrable
    (μ := P) (f := completedJumpCompensatedSquare i F ω start)
    (martingale_completedJumpCompensatedSquare i F ω start) hτ hσ
    (firstArrivalAfter_mono (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)))
    (firstArrivalAfter_ne_top_ae ω start t) hτint hσint
    (uniformIntegrable_stoppedCompletedJumpCompensatedSquare_min i F ω start hτ
      (firstArrivalAfter_ne_top_ae ω start t) (summable_tail_firstArrivalAfter ω start t))
    (uniformIntegrable_stoppedCompletedJumpCompensatedSquare_min i F ω start hσ
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s))
  exact hmain.symm

lemma adapted_stoppedCompletedJumpCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedArrivalRealTimeFiltration
      (stoppedCompletedJumpCompensatedSquareProcess i F ω start) := by
  intro s
  exact (measurable_stoppedValue
    (martingale_completedJumpCompensatedSquare i F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))).stronglyMeasurable

lemma integrable_stoppedCompletedJumpCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedCompletedJumpCompensatedSquareProcess i F ω start s)
      (independentQuenchedLaw ω start) := by
  change Integrable (completedJumpTerminalCompensatedSquare i F ω start
    (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start)
  rw [independentQuenchedLaw_eq_dynkin]
  exact integrable_completedJumpTerminalCompensatedSquare i F ω start
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))
    (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)

/-- The stopped compensated square is a genuine real-indexed martingale for
the literal completed-arrival filtration. -/
theorem martingale_stoppedCompletedJumpCompensatedSquareProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (stoppedCompletedJumpCompensatedSquareProcess i F ω start)
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  refine ⟨adapted_stoppedCompletedJumpCompensatedSquareProcess i F ω start, ?_⟩
  intro s t hst
  exact condExp_completedJumpCompensatedSquare_firstArrivalAfter i F ω start hst


/-- The centered completed-holding defect sampled at the first arrival after
real time. -/
noncomputable def stoppedHoldingBracketDefectRealTimeProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℝ≥0 → QuenchedSpace → ℝ := fun s =>
  stoppedValue (holdingBracketDefectProcess i F ω start) (firstArrivalAfter (s : ℝ))

/-- Ordered first-arrival sampling of the holding defect, using its existing
uniform conditional increment bound rather than the UI proof needed for the
square. -/
theorem condExp_holdingBracketDefectProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
    (independentQuenchedLaw ω start)[
      stoppedValue (holdingBracketDefectProcess i F ω start)
        (firstArrivalAfter (t : ℝ)) | hσ.measurableSpace] =ᵐ[
      independentQuenchedLaw ω start]
      stoppedValue (holdingBracketDefectProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) := by
  dsimp only
  rw [independentQuenchedLaw_eq_dynkin]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hτ := isStoppingTime_firstArrivalAfter (s := (t : ℝ)) (by positivity)
  have hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have hmain := stoppedValue_ae_eq_condExp_of_le_unbounded
    (μ := P) (f := holdingBracketDefectProcess i F ω start)
    (martingale_holdingBracketDefectProcess i F ω start) hτ hσ
    (firstArrivalAfter_mono (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)))
    (firstArrivalAfter_ne_top_ae ω start t)
    (holdingBracketDefectL1Bound_nonneg i F ω start)
    (setIntegral_norm_holdingBracketDefectProcess_step_le i F ω start)
    (summable_tail_firstArrivalAfter ω start t)
    (summable_tail_firstArrivalAfter ω start s)
  exact hmain.symm

lemma adapted_stoppedHoldingBracketDefectRealTimeProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedArrivalRealTimeFiltration
      (stoppedHoldingBracketDefectRealTimeProcess i F ω start) := by
  intro s
  exact (measurable_stoppedValue
    (martingale_holdingBracketDefectProcess i F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))).stronglyMeasurable

lemma integrable_stoppedHoldingBracketDefectRealTimeProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedHoldingBracketDefectRealTimeProcess i F ω start s)
      (independentQuenchedLaw ω start) := by
  change Integrable (stoppedValue (holdingBracketDefectProcess i F ω start)
    (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start)
  rw [independentQuenchedLaw_eq_dynkin]
  exact integrable_holdingBracketDefectProcess_firstArrivalAfter i F ω start s

/-- The stopped holding defect is also a real-indexed martingale for the same
completed-arrival filtration. -/
theorem martingale_stoppedHoldingBracketDefectRealTimeProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (stoppedHoldingBracketDefectRealTimeProcess i F ω start)
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  refine ⟨adapted_stoppedHoldingBracketDefectRealTimeProcess i F ω start, ?_⟩
  intro s t hst
  exact condExp_holdingBracketDefectProcess_firstArrivalAfter i F ω start hst

/-- Difference of the two stopped martingale primitives. Its physical form is
proved below, with no current or residue term discarded. -/
noncomputable def physicalSquareResidualProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℝ≥0 → QuenchedSpace → ℝ :=
  stoppedCompletedJumpCompensatedSquareProcess i F ω start -
    stoppedHoldingBracketDefectRealTimeProcess i F ω start

/-- The residual primitive is a genuine real-time martingale for the literal
completed-arrival filtration. -/
theorem martingale_physicalSquareResidualProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (physicalSquareResidualProcess i F ω start)
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  exact (martingale_stoppedCompletedJumpCompensatedSquareProcess i F ω start).sub
    (martingale_stoppedHoldingBracketDefectRealTimeProcess i F ω start)


/-- The complete remaining-current and unfinished self/cross correction that
separates the occupied-square process from its stopped martingale primitive. -/
noncomputable def physicalCurrentResidueCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  currentJumpPhysicalBracketOccupation i F ω start s z +
    unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)

/-- Exact physical identification of the residual martingale. The positive
remaining-current occupation and the signed unfinished self/cross residue are
both retained. -/
theorem physicalSquareResidualProcess_ae_eq_occupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    physicalSquareResidualProcess i F ω start s =ᵐ[independentQuenchedLaw ω start]
      fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) -
        fixedTimePhysicalBracketOccupation i F ω start s z -
        physicalCurrentResidueCorrection i F ω start s z := by
  let P := independentQuenchedLaw ω start
  have hX := normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation
    i F ω start s
  have hO := firstArrivalPhysicalBracketOccupation_ae_eq_fixed_add_current i F ω start s
  filter_upwards [hX, hO] with z hz hoz
  change completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ)) z -
    stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z = _
  unfold physicalCurrentResidueCorrection
  rw [hz, hoz]
  ring

/-- The physical square minus occupied bracket and the full current/residue
correction is conditionally constant along every completed-arrival interval. -/
theorem condExp_physicalSquare_sub_occupation_sub_currentResidue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) -
        fixedTimePhysicalBracketOccupation i F ω start t z -
        physicalCurrentResidueCorrection i F ω start t z |
      firstArrivalPastSigma s] =ᵐ[P]
      fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) -
        fixedTimePhysicalBracketOccupation i F ω start s z -
        physicalCurrentResidueCorrection i F ω start s z := by
  let P := independentQuenchedLaw ω start
  have hrepT := physicalSquareResidualProcess_ae_eq_occupation i F ω start t
  have hrepS := physicalSquareResidualProcess_ae_eq_occupation i F ω start s
  have hM := (martingale_physicalSquareResidualProcess i F ω start).condExp_ae_eq hst
  have hchange : P[physicalSquareResidualProcess i F ω start t |
      firstArrivalPastSigma s] =ᵐ[P]
      P[fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) -
        fixedTimePhysicalBracketOccupation i F ω start t z -
        physicalCurrentResidueCorrection i F ω start t z |
        firstArrivalPastSigma s] :=
    condExp_congr_ae hrepT
  exact hchange.symm.trans (hM.trans hrepS)

/-- **Complete-interval conditional compensation-defect law.** Occupied
bracket alone compensates the diagonal square exactly up to the conditional
increment of remaining-current occupation plus unfinished self/cross residue.
No term is cancelled and no independence or desired response is assumed. -/
theorem condExp_occupiedSquare_compensationDefect
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) -
        fixedTimePhysicalBracketOccupation i F ω start t z |
      firstArrivalPastSigma s] =ᵐ[P]
      fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) -
        fixedTimePhysicalBracketOccupation i F ω start s z +
        P[physicalCurrentResidueCorrection i F ω start t |
          firstArrivalPastSigma s] z -
        physicalCurrentResidueCorrection i F ω start s z := by
  let P := independentQuenchedLaw ω start
  let N := firstArrivalPastSigma s
  let Y : ℝ≥0 → QuenchedSpace → ℝ := fun u z =>
    Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (u : ℝ)) - fixedTimePhysicalBracketOccupation i F ω start u z
  let D := physicalCurrentResidueCorrection i F ω start
  have hX2 : Integrable (fun z => Complex.normSq
      (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ))) P := by
    have h := (memLp_realizedContinuousCorrectedProcess_two i F ω start t).integrable_norm_pow
      (by norm_num)
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hO : Integrable (fixedTimePhysicalBracketOccupation i F ω start t) P :=
    integrable_fixedTimePhysicalBracketOccupation i F ω start t
  have hU : Integrable (currentJumpPhysicalBracketOccupation i F ω start t) P :=
    integrable_currentJumpPhysicalBracketOccupation i F ω start t
  have hR : Integrable (fun z => unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (t : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start t z)) P :=
    integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start t
  have hD : Integrable (D t) P := hU.add hR
  have hY : Integrable (Y t) P := hX2.sub hO
  have hdecomp : (fun z => Y t z) =ᵐ[P] (fun z => Y t z - D t z + D t z) := by
    filter_upwards with z
    ring
  have hchange : P[Y t | N] =ᵐ[P] P[fun z => Y t z - D t z + D t z | N] :=
    condExp_congr_ae hdecomp
  have hadd : P[fun z => Y t z - D t z + D t z | N] =ᵐ[P]
      fun z => P[fun z => Y t z - D t z | N] z + P[D t | N] z :=
    condExp_add (hY.sub hD) hD N
  have hcomp := condExp_physicalSquare_sub_occupation_sub_currentResidue i F ω start hst
  change P[Y t | N] =ᵐ[P] fun z => Y s z + P[D t | N] z - D s z
  filter_upwards [hchange, hadd, hcomp] with z hchangez haddz hcompz
  calc
    P[Y t | N] z = P[fun z => Y t z - D t z + D t z | N] z := hchangez
    _ = P[fun z => Y t z - D t z | N] z + P[D t | N] z := haddz
    _ = (Y s z - D s z) + P[D t | N] z := by rw [hcompz]
    _ = Y s z + P[D t | N] z - D s z := by ring

/-- Independent normalization client: the new residual martingale has zero
expectation at every deterministic time. This uses the two stopped
zero-expectation theorems, not the older fixed-time physical moment bridge. -/
theorem integral_physicalSquareResidualProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    (∫ z, physicalSquareResidualProcess i F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  have hCint := integrable_stoppedCompletedJumpCompensatedSquareProcess i F ω start s
  have hHint := integrable_stoppedHoldingBracketDefectRealTimeProcess i F ω start s
  have hCzero : (∫ z, stoppedCompletedJumpCompensatedSquareProcess i F ω start s z ∂P) = 0 := by
    change (∫ z, completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ)) z ∂P) = 0
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_completedJumpTerminalCompensatedSquare i F ω start
      (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hHzero : (∫ z, stoppedHoldingBracketDefectRealTimeProcess i F ω start s z ∂P) = 0 := by
    change (∫ z, stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z ∂P) = 0
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_holdingBracketDefectProcess_firstArrivalAfter i F ω start s
  change (∫ z, stoppedCompletedJumpCompensatedSquareProcess i F ω start s z -
    stoppedHoldingBracketDefectRealTimeProcess i F ω start s z ∂P) = 0
  rw [integral_sub hCint hHint, hCzero, hHzero, sub_zero]

end

end SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
