import SquareIce.Probability.QuenchedJ1BoundedLaw

/-!
# Globally continuous endpoint evaluation for bounded-horizon `J₁`

Every increasing homeomorphism of a bounded time interval fixes its two
endpoints.  Consequently, unlike evaluation at an interior time, evaluation at
either endpoint is globally continuous for the bounded-horizon Skorokhod `J₁`
metric.  This file proves that fact directly from one small distortion and
then applies continuous mapping in distribution.

The application to square ice transports a *whole-path* convergence premise to
joint start/terminal convergence and to the literal normalized terminal walker.
It does not construct path convergence, prove tightness, or pass from separate
finite-dimensional marginals to a path law.  The canonical Brownian terminal
law and its two Gaussian coordinates are also identified.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- The left endpoint of the literal bounded horizon. -/
def horizonStart (U : ℝ≥0) : Horizon U :=
  ⟨0, le_rfl, by positivity⟩

/-- The right endpoint of the literal bounded horizon. -/
def horizonEnd (U : ℝ≥0) : Horizon U :=
  ⟨(U : ℝ), by positivity, le_rfl⟩

@[simp] lemma horizonStart_coe (U : ℝ≥0) : (horizonStart U : ℝ) = 0 := rfl
@[simp] lemma horizonEnd_coe (U : ℝ≥0) : (horizonEnd U : ℝ) = (U : ℝ) := rfl

lemma horizonStart_le (U : ℝ≥0) (t : Horizon U) : horizonStart U ≤ t := t.2.1
lemma le_horizonEnd (U : ℝ≥0) (t : Horizon U) : t ≤ horizonEnd U := t.2.2

/-- Every bounded-horizon time change fixes the left endpoint. -/
@[simp] lemma timeChange_start {U : ℝ≥0} (e : TimeChange U) :
    e (horizonStart U) = horizonStart U := by
  apply le_antisymm
  · have h := e.monotone (horizonStart_le U (e.symm (horizonStart U)))
    simpa only [e.apply_symm_apply] using h
  · exact horizonStart_le U _

/-- Every bounded-horizon time change fixes the right endpoint. -/
@[simp] lemma timeChange_end {U : ℝ≥0} (e : TimeChange U) :
    e (horizonEnd U) = horizonEnd U := by
  apply le_antisymm
  · exact le_horizonEnd U _
  · have h := e.monotone (le_horizonEnd U (e.symm (horizonEnd U)))
    simpa only [e.apply_symm_apply] using h

/-- Evaluation is continuous along `J₁` convergence at any time fixed by every
increasing time change.  No continuity of the limiting path is needed. -/
theorem tendsto_eval_of_tendsto_of_timeChange_fixed
    {ι : Type*} {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    {l : Filter ι} {u : ι → CadlagInterval U E} {x : CadlagInterval U E}
    {t : Horizon U} (ht : ∀ e : TimeChange U, e t = t)
    (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => u i t) l (𝓝 (x t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hrε : r ≤ ε := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  have hevent : ∀ᶠ i in l, edist (u i) x < ENNReal.ofReal r :=
    (EMetric.tendsto_nhds.mp hu) (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  filter_upwards [hevent] with i hi
  have hdist : j1EDist x (u i) < ENNReal.ofReal r := by
    change j1EDist (u i) x < ENNReal.ofReal r at hi
    simpa only [j1EDist_comm] using hi
  obtain ⟨e, he⟩ : ∃ e : TimeChange U, distortion x (u i) e < ENNReal.ofReal r :=
    iInf_lt_iff.mp hdist
  have hpath : boundedEDist (x (e.symm t)) (u i t) < ENNReal.ofReal r := by
    calc
      boundedEDist (x (e.symm t)) (u i t) =
          boundedEDist (x (e.symm t)) (u i (e (e.symm t))) := by
            rw [e.apply_symm_apply]
      _ ≤ pathDistortion x (u i) e :=
        le_iSup (fun s => boundedEDist (x s) (u i (e s))) (e.symm t)
      _ ≤ distortion x (u i) e := le_max_right _ _
      _ < ENNReal.ofReal r := he
  rw [ht e.symm] at hpath
  simpa only [dist_comm] using
    (dist_lt_of_boundedEDist_lt_ofReal hr1 hpath).trans_le hrε

/-- Left-endpoint evaluation is globally continuous for bounded `J₁`. -/
theorem continuous_eval_start {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E] :
    Continuous (fun x : CadlagInterval U E => x (horizonStart U)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact tendsto_eval_of_tendsto_of_timeChange_fixed
    (fun e => timeChange_start e) tendsto_id

/-- Right-endpoint evaluation is globally continuous for bounded `J₁`. -/
theorem continuous_eval_end {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E] :
    Continuous (fun x : CadlagInterval U E => x (horizonEnd U)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact tendsto_eval_of_tendsto_of_timeChange_fixed
    (fun e => timeChange_end e) tendsto_id

lemma measurable_eval_start {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun x : CadlagInterval U E => x (horizonStart U)) :=
  continuous_eval_start.measurable

lemma measurable_eval_end {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun x : CadlagInterval U E => x (horizonEnd U)) :=
  continuous_eval_end.measurable

/-- Joint evaluation at both endpoints is globally continuous. -/
theorem continuous_eval_start_end {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E] :
    Continuous (fun x : CadlagInterval U E =>
      (x (horizonStart U), x (horizonEnd U))) :=
  continuous_eval_start.prodMk continuous_eval_end

/-- Distribution transport through left-endpoint evaluation. -/
theorem tendstoInDistribution_eval_start
    {ι E Ω' : Type*} {Ω : ι → Type*} {U : ℝ≥0} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (X : (i : ι) → Ω i → CadlagInterval U E) (Z : Ω' → CadlagInterval U E)
    {l : Filter ι} (h : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution (fun i ω => X i ω (horizonStart U)) l
      (fun ω => Z ω (horizonStart U)) μ μ' := by
  simpa only [Function.comp_def] using h.continuous_comp continuous_eval_start

/-- Distribution transport through right-endpoint evaluation. -/
theorem tendstoInDistribution_eval_end
    {ι E Ω' : Type*} {Ω : ι → Type*} {U : ℝ≥0} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (X : (i : ι) → Ω i → CadlagInterval U E) (Z : Ω' → CadlagInterval U E)
    {l : Filter ι} (h : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution (fun i ω => X i ω (horizonEnd U)) l
      (fun ω => Z ω (horizonEnd U)) μ μ' := by
  simpa only [Function.comp_def] using h.continuous_comp continuous_eval_end

/-- Joint distribution transport through both endpoint evaluations. -/
theorem tendstoInDistribution_eval_start_end
    {ι E Ω' : Type*} {Ω : ι → Type*} {U : ℝ≥0} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (X : (i : ι) → Ω i → CadlagInterval U E) (Z : Ω' → CadlagInterval U E)
    {l : Filter ι} (h : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution
      (fun i ω => (X i ω (horizonStart U), X i ω (horizonEnd U))) l
      (fun ω => (Z ω (horizonStart U), Z ω (horizonEnd U))) μ μ' := by
  simpa only [Function.comp_def] using h.continuous_comp continuous_eval_start_end

/-- The terminal value of the literal scaled square-ice path at a positive
acceleration parameter, including the exact `T*U` physical time. -/
@[simp] lemma scaledSquareIcePath_end_of_ne_zero {U T : ℝ≥0}
    (hT : T ≠ 0) (a : ℝ) (start : InfiniteVolume.Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    scaledSquareIcePath U T a start z (horizonEnd U) =
      a⁻¹ • SquareIce.euclideanEmbed
        (quenchedContinuousPath start z ((T : ℝ) * (U : ℝ))) := by
  simp [hT, horizonEnd]

/-- The Brownian path evaluated at its right endpoint is the supplied planar
process at the same nonnegative time. -/
@[simp] lemma brownianPath_end (U : ℝ≥0) {Ω : Type*}
    (B : Axis → ℝ≥0 → Ω → ℝ) (hB : ∀ ω i, Continuous (B i · ω)) (ω : Ω) :
    brownianPath U B hB ω (horizonEnd U) =
      WithLp.toLp 2 (B 0 U ω, B 1 U ω) := by
  simp [horizonEnd]

@[simp] lemma StandardPlanarBrownianModel.path_end (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) (ω : M.Ω) :
    M.path U ω (horizonEnd U) =
      WithLp.toLp 2 (M.B 0 U ω, M.B 1 U ω) := by
  exact brownianPath_end U M.B M.isStandard.cont ω

/-- A faithful quenched bounded-`J₁` premise implies convergence of the literal
normalized terminal square-ice walker to the two Brownian coordinates at `U`.
The input is convergence of whole paths, not a marginal hypothesis. -/
theorem tendstoInDistribution_quenchedTerminal_of_localJ1
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (start : Lattice) (U : ℝ≥0)
    (h : QuenchedLocalJ1Convergence D sbar M ω start) :
    TendstoInDistribution
      (fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start z
        (horizonEnd U)) atTop
      (fun η => WithLp.toLp 2 (M.B 0 U η, M.B 1 U η))
      (fun _ => independentQuenchedLaw ω start) M.P := by
  simpa only [StandardPlanarBrownianModel.path_end] using
    tendstoInDistribution_eval_end _ _ (h U)

/-- The same whole-path premise gives joint start/terminal convergence, rather
than only two separately transported marginal statements. -/
theorem tendstoInDistribution_quenchedStartEnd_of_localJ1
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (start : Lattice) (U : ℝ≥0)
    (h : QuenchedLocalJ1Convergence D sbar M ω start) :
    TendstoInDistribution
      (fun T z =>
        (scaledSquareIcePath U T (paperSpatialScale sbar T) start z (horizonStart U),
         scaledSquareIcePath U T (paperSpatialScale sbar T) start z (horizonEnd U)))
      atTop
      (fun η => (M.path U η (horizonStart U), M.path U η (horizonEnd U)))
      (fun _ => independentQuenchedLaw ω start) M.P := by
  exact tendstoInDistribution_eval_start_end _ _ (h U)

/-- Terminal Brownian path measurability follows from global continuity of
right-endpoint evaluation, not from product-trajectory measurability. -/
lemma StandardPlanarBrownianModel.aemeasurable_terminalPath
    (U : ℝ≥0) (M : StandardPlanarBrownianModel) :
    AEMeasurable (fun ω => M.path U ω (horizonEnd U)) M.P :=
  measurable_eval_end.aemeasurable.comp_aemeasurable (M.aemeasurable_path U)

/-- Two standard planar Brownian models have the same terminal path law on the
actual Euclidean state space. -/
theorem StandardPlanarBrownianModel.terminalPathLaw_eq (U : ℝ≥0)
    (M N : StandardPlanarBrownianModel) :
    M.P.map (fun ω => M.path U ω (horizonEnd U)) =
      N.P.map (fun ω => N.path U ω (horizonEnd U)) := by
  have hmap := congrArg
    (Measure.map (fun x : CadlagInterval U (WithLp 2 (ℝ × ℝ)) => x (horizonEnd U)))
    (M.j1PathLaw_eq U N)
  simp only [StandardPlanarBrownianModel.j1PathLaw] at hmap
  rw [AEMeasurable.map_map_of_aemeasurable measurable_eval_end.aemeasurable
      (M.aemeasurable_path U),
    AEMeasurable.map_map_of_aemeasurable measurable_eval_end.aemeasurable
      (N.aemeasurable_path U)] at hmap
  exact hmap

/-- The first coordinate of the canonical Brownian terminal law has exactly
variance `U`, including the degenerate zero-horizon case. -/
theorem StandardPlanarBrownianModel.terminalPathLaw_fst (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) :
    M.P.map (fun ω => (M.path U ω (horizonEnd U)).fst) = gaussianReal 0 U := by
  simpa only [StandardPlanarBrownianModel.path_end, WithLp.toLp_fst] using
    (M.isStandard.isBrownianReal 0).hasLaw_eval U |>.map_eq

/-- The second coordinate of the canonical Brownian terminal law has exactly
variance `U`, including the degenerate zero-horizon case. -/
theorem StandardPlanarBrownianModel.terminalPathLaw_snd (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) :
    M.P.map (fun ω => (M.path U ω (horizonEnd U)).snd) = gaussianReal 0 U := by
  simpa only [StandardPlanarBrownianModel.path_end, WithLp.toLp_snd] using
    (M.isStandard.isBrownianReal 1).hasLaw_eval U |>.map_eq

/-- Covariance identification for the actual terminal path coordinates:
within one axis the covariance is `U`. -/
theorem StandardPlanarBrownianModel.terminal_covariance_self (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) :
    cov[fun ω => (M.path U ω (horizonEnd U)).fst,
      fun ω => (M.path U ω (horizonEnd U)).fst; M.P] = (U : ℝ) := by
  simpa only [StandardPlanarBrownianModel.path_end, WithLp.toLp_fst,
    if_pos, min_self] using M.isStandard.covariance 0 0 U U

/-- Covariance identification for the actual terminal path coordinates:
the two coordinate covariances vanish.  This is a property of the supplied
standard Brownian model, not an independence assertion inferred for square
ice. -/
theorem StandardPlanarBrownianModel.terminal_covariance_offdiag (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) :
    cov[fun ω => (M.path U ω (horizonEnd U)).fst,
      fun ω => (M.path U ω (horizonEnd U)).snd; M.P] = 0 := by
  simpa [StandardPlanarBrownianModel.path_end] using
    M.isStandard.covariance 0 1 U U

end
end SquareIce.FullPlaneWalk.QuenchedJ1
