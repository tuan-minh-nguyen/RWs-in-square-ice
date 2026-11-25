import SquareIce.Probability.QuenchedJ1AnnealedEndpoint
import SquareIce.Probability.CompletedJumpStoppedBracket
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Truncated and uniformly integrable annealed terminal moments

The Wave 77 annealed start/terminal theorem is transported to scalar terminal
coordinate products.  A continuous hard cutoff gives an unconditional bounded
quadratic limit.  For the unbounded product, ordinary `UniformIntegrable` in
`L¹` of the actual square-ice family is retained explicitly and combined with
the cutoff limit.  The terminal maximal-L² estimate alone is not claimed to
supply this stronger hypothesis.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory
  BoundedContinuousFunction

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- Odd hard clipping of a real scalar. -/
def realClip (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma continuous_realClip (R : ℝ) : Continuous (realClip R) := by
  unfold realClip
  fun_prop

private lemma realClip_of_mem_Icc {R x : ℝ} (hlo : -R ≤ x) (hhi : x ≤ R) :
    realClip R x = x := by
  simp [realClip, min_eq_right hhi, max_eq_right hlo]

private lemma realClip_of_lt_neg {R x : ℝ} (hR : 0 ≤ R) (hx : x < -R) :
    realClip R x = -R := by
  have hxR : x ≤ R := by linarith
  simp [realClip, min_eq_right hxR, max_eq_left hx.le]

private lemma realClip_of_gt {R x : ℝ} (hR : 0 ≤ R) (hx : R < x) :
    realClip R x = R := by
  simp [realClip, min_eq_left hx.le, max_eq_right (by linarith : -R ≤ R)]

private lemma norm_realClip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    ‖realClip R x‖ ≤ R := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma realClip_eq_self_of_norm_lt {R x : ℝ}
    (hx : ‖x‖ < R) : realClip R x = x := by
  rw [Real.norm_eq_abs, abs_lt] at hx
  exact realClip_of_mem_Icc hx.1.le hx.2.le

private lemma norm_sub_realClip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    ‖x - realClip R x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases lt_or_ge x (-R) with hxlo | hxlo
  · rw [realClip_of_lt_neg hR hxlo]
    rw [sub_neg_eq_add, abs_of_nonpos (by linarith : x + R ≤ 0), abs_of_nonpos (by linarith : x ≤ 0)]
    linarith
  · rcases le_or_gt x R with hxhi | hxhi
    · rw [realClip_of_mem_Icc hxlo hxhi]
      simp
    · rw [realClip_of_gt hR hxhi]
      rw [abs_of_pos (by linarith : 0 < x - R), abs_of_pos (by linarith : 0 < x)]
      linarith

private def realClipBCF (R : ℝ) (hR : 0 ≤ R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨realClip R, continuous_realClip R⟩ (2 * R)
    (fun x y => by
      rw [Real.dist_eq]
      calc
        |realClip R x - realClip R y| ≤ |realClip R x| + |realClip R y| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (realClip R x) (-realClip R y)
        _ ≤ R + R := add_le_add (norm_realClip_le hR x) (norm_realClip_le hR y)
        _ = 2 * R := by ring)

private lemma tendsto_integral_realClip_of_tendstoInDistribution
    {ι Ω Ω' : Type*} {l : Filter ι} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hD : TendstoInDistribution X l Z (fun _ => μ) μ') {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun i => ∫ ω, realClip R (X i ω) ∂μ) l
      (𝓝 (∫ ω, realClip R (Z ω) ∂μ')) := by
  let f := realClipBCF R hR
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hD.tendsto f
  have hmapX (i : ι) :
      (∫ x, f x ∂μ.map (X i)) = ∫ ω, f (X i ω) ∂μ :=
    integral_map (hD.forall_aemeasurable i) f.continuous.stronglyMeasurable.aestronglyMeasurable
  have hmapZ : (∫ x, f x ∂μ'.map Z) = ∫ ω, f (Z ω) ∂μ' :=
    integral_map hD.aemeasurable_limit f.continuous.stronglyMeasurable.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk] at ht
  simp_rw [hmapX, hmapZ] at ht
  exact ht

private lemma eLpNorm_real_tail_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} {C D : ℝ≥0} (hCD : C ≤ D) :
    eLpNorm ({x | D ≤ ‖f x‖₊}.indicator f) 1 μ ≤
      eLpNorm ({x | C ≤ ‖f x‖₊}.indicator f) 1 μ := by
  apply eLpNorm_mono
  intro x
  by_cases hx : D ≤ ‖f x‖₊
  · rw [norm_indicator_eq_indicator_norm]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, hCD.trans hx, if_true]
    exact le_rfl
  · rw [norm_indicator_eq_indicator_norm]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, if_false]
    exact norm_nonneg _

private lemma norm_integral_sub_realClip_le_of_tail
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) {C : ℝ≥0}
    (hclip : Integrable (fun ω => realClip (C : ℝ) (f ω)) μ)
    {ε : ℝ} (hε : 0 < ε)
    (htail : eLpNorm ({x | C ≤ ‖f x‖₊}.indicator f) 1 μ ≤ ENNReal.ofReal ε) :
    ‖∫ ω, (f ω - realClip (C : ℝ) (f ω)) ∂μ‖ ≤ ε := by
  have hs : NullMeasurableSet {x | C ≤ ‖f x‖₊} μ :=
    aestronglyMeasurable_const.nullMeasurableSet_le hf.1.nnnorm
  have htail_int : Integrable ({x | C ≤ ‖f x‖₊}.indicator f) μ := hf.indicator₀ hs
  have htail_real : (∫ ω, ‖{x | C ≤ ‖f x‖₊}.indicator f ω‖ ∂μ) ≤ ε := by
    apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    rw [ofReal_integral_norm_eq_lintegral_enorm htail_int,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact htail
  have hres_int : Integrable (fun ω => f ω - realClip (C : ℝ) (f ω)) μ := hf.sub hclip
  calc
    ‖∫ ω, (f ω - realClip (C : ℝ) (f ω)) ∂μ‖ ≤
        ∫ ω, ‖f ω - realClip (C : ℝ) (f ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖{x | C ≤ ‖f x‖₊}.indicator f ω‖ ∂μ := by
      apply integral_mono_ae hres_int.norm htail_int.norm
      filter_upwards with ω
      by_cases hω : C ≤ ‖f ω‖₊
      · rw [norm_indicator_eq_indicator_norm]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω, if_true]
        exact norm_sub_realClip_le C.coe_nonneg (f ω)
      · have hnorm : ‖f ω‖ < (C : ℝ) := by
          exact_mod_cast (lt_of_not_ge hω)
        rw [realClip_eq_self_of_norm_lt hnorm]
        simp
    _ ≤ ε := htail_real

/-- Convergence in distribution upgrades to convergence of expectations when
the scalar family itself is uniformly integrable in `L¹`. -/
theorem tendsto_integral_of_tendstoInDistribution_of_uniformIntegrable
    {ι Ω Ω' : Type*} {l : Filter ι} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hD : TendstoInDistribution X l Z (fun _ => μ) μ')
    (hX : UniformIntegrable X 1 μ) (hZ : Integrable Z μ') :
    Tendsto (fun i => ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, Z ω ∂μ')) := by
  have hXi (i : ι) : Integrable (X i) μ := memLp_one_iff_integrable.mp (hX.memLp i)
  have hclipX (R : ℝ) (hR : 0 ≤ R) (i : ι) : Integrable (fun ω => realClip R (X i ω)) μ := by
    refine Integrable.of_bound
      (((continuous_realClip R).measurable.comp_aemeasurable
        (hD.forall_aemeasurable i)).aestronglyMeasurable) R ?_
    exact Eventually.of_forall (fun ω => norm_realClip_le hR (X i ω))
  have hclipZ (R : ℝ) (hR : 0 ≤ R) : Integrable (fun ω => realClip R (Z ω)) μ' := by
    refine Integrable.of_bound
      (((continuous_realClip R).measurable.comp_aemeasurable
        hD.aemeasurable_limit).aestronglyMeasurable) R ?_
    exact Eventually.of_forall (fun ω => norm_realClip_le hR (Z ω))
  have hZ_ui : UniformIntegrable (fun _ : Unit => Z) 1 μ' :=
    uniformIntegrable_const (by simp) (by simp) (memLp_one_iff_integrable.mpr hZ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨CX, hCX⟩ := hX.spec one_ne_zero ENNReal.one_ne_top hε3
  obtain ⟨CZ, hCZ⟩ := hZ_ui.spec one_ne_zero ENNReal.one_ne_top hε3
  let C : ℝ≥0 := max CX CZ
  have htailX (i : ι) :
      eLpNorm ({x | C ≤ ‖X i x‖₊}.indicator (X i)) 1 μ ≤ ENNReal.ofReal (ε / 3) :=
    (eLpNorm_real_tail_mono (le_max_left CX CZ)).trans (hCX i)
  have htailZ :
      eLpNorm ({x | C ≤ ‖Z x‖₊}.indicator Z) 1 μ' ≤ ENNReal.ofReal (ε / 3) :=
    (eLpNorm_real_tail_mono (le_max_right CX CZ)).trans (hCZ ())
  have hcut := tendsto_integral_realClip_of_tendstoInDistribution hD C.coe_nonneg
  filter_upwards [Metric.tendsto_nhds.mp hcut (ε / 3) hε3] with i hi
  have hresX := norm_integral_sub_realClip_le_of_tail (hXi i)
    (hclipX (C : ℝ) C.coe_nonneg i) hε3 (htailX i)
  have hresZ := norm_integral_sub_realClip_le_of_tail hZ
    (hclipZ (C : ℝ) C.coe_nonneg) hε3 htailZ
  have hdistX : dist (∫ ω, X i ω ∂μ) (∫ ω, realClip (C : ℝ) (X i ω) ∂μ) ≤ ε / 3 := by
    rw [Real.dist_eq, ← integral_sub (hXi i) (hclipX (C : ℝ) C.coe_nonneg i),
      ← Real.norm_eq_abs]
    exact hresX
  have hdistZ : dist (∫ ω, realClip (C : ℝ) (Z ω) ∂μ') (∫ ω, Z ω ∂μ') ≤ ε / 3 := by
    rw [dist_comm, Real.dist_eq, ← integral_sub hZ (hclipZ (C : ℝ) C.coe_nonneg),
      ← Real.norm_eq_abs]
    exact hresZ
  calc
    dist (∫ ω, X i ω ∂μ) (∫ ω, Z ω ∂μ') ≤
        dist (∫ ω, X i ω ∂μ) (∫ ω, realClip (C : ℝ) (X i ω) ∂μ) +
        dist (∫ ω, realClip (C : ℝ) (X i ω) ∂μ) (∫ ω, realClip (C : ℝ) (Z ω) ∂μ') +
        dist (∫ ω, realClip (C : ℝ) (Z ω) ∂μ') (∫ ω, Z ω ∂μ') :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- Coordinate `i : Fin 2` of the terminal planar Euclidean value. -/
def planarCoordinate (i : Axis) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  if i = 0 then x.fst else x.snd

private lemma continuous_planarCoordinate (i : Axis) :
    Continuous (planarCoordinate i) := by
  change Continuous (fun x : WithLp 2 (ℝ × ℝ) => if i = 0 then x.fst else x.snd)
  by_cases hi : i = 0
  · simp only [hi, if_true]
    exact WithLp.continuous_fst _ _ _
  · simp only [hi, if_false]
    exact WithLp.continuous_snd _ _ _

@[simp] private lemma planarCoordinate_path_end (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) (i : Axis) (ω : M.Ω) :
    planarCoordinate i (M.path U ω (horizonEnd U)) = M.B i U ω := by
  fin_cases i <;> simp [planarCoordinate]

/-- The scalar terminal coordinate product on the literal annealed sample,
including the regular-clock fallback through `scaledSquareIceEvaluation`. -/
def annealedTerminalCross (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) : ℝ :=
  planarCoordinate i (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z) true) *
  planarCoordinate j (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z) true)

/-- The same coordinate product for the supplied standard Brownian model. -/
def standardBrownianTerminalCross (M : StandardPlanarBrownianModel) (U : ℝ≥0)
    (i j : Axis) (ω : M.Ω) : ℝ :=
  planarCoordinate i (M.path U ω (horizonEnd U)) *
    planarCoordinate j (M.path U ω (horizonEnd U))

private lemma stronglyMeasurable_annealedTerminalCross
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    StronglyMeasurable (annealedTerminalCross sbar U T i j) := by
  have hv : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      scaledSquareIceEvaluation U T (startEndTime U) (paperSpatialScale sbar T) 0
        (dropAnnealedEnvironment z)) :=
    (measurable_scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0).comp measurable_dropAnnealedEnvironment
  exact (((continuous_planarCoordinate i).stronglyMeasurable.comp_measurable
    ((measurable_pi_apply true).comp hv)).mul
    ((continuous_planarCoordinate j).stronglyMeasurable.comp_measurable
      ((measurable_pi_apply true).comp hv)))

private lemma memLp_standardBrownian_coordinate (M : StandardPlanarBrownianModel)
    (U : ℝ≥0) (i : Axis) : MemLp (M.B i U) 2 M.P :=
  (M.isStandard.gaussian.hasGaussianLaw_eval (i, U)).memLp_two

private lemma integrable_standardBrownianTerminalCross
    (M : StandardPlanarBrownianModel) (U : ℝ≥0) (i j : Axis) :
    Integrable (standardBrownianTerminalCross M U i j) M.P := by
  have hi := memLp_standardBrownian_coordinate M U i
  have hj := memLp_standardBrownian_coordinate M U j
  change Integrable (fun ω => planarCoordinate i (M.path U ω (horizonEnd U)) *
    planarCoordinate j (M.path U ω (horizonEnd U))) M.P
  exact (hi.integrable_mul hj).congr (Eventually.of_forall fun ω => by
    simp only [planarCoordinate_path_end, Pi.mul_apply])

/-- Exact continuous mapping of the Wave 77 joint endpoint theorem to the
terminal coordinate product. -/
theorem tendstoInDistribution_annealedTerminalCross_of_ae_quenched
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    (U : ℝ≥0) (i j : Axis) :
    TendstoInDistribution (fun T z => annealedTerminalCross sbar U T i j z) atTop
      (standardBrownianTerminalCross M U i j)
      (fun _ => independentAnnealedLaw D 0) M.P := by
  have h := tendstoInDistribution_annealedStartEndEvaluation_of_ae_quenched
    D sbar M hquenched U
  have hc : Continuous (fun v : Bool → WithLp 2 (ℝ × ℝ) =>
      planarCoordinate i (v true) * planarCoordinate j (v true)) := by
    exact ((continuous_planarCoordinate i).comp (continuous_apply true)).mul
      ((continuous_planarCoordinate j).comp (continuous_apply true))
  change TendstoInDistribution (fun T z => annealedTerminalCross sbar U T i j z) atTop
    (fun ω => planarCoordinate i (M.path U ω (horizonEnd U)) *
      planarCoordinate j (M.path U ω (horizonEnd U)))
    (fun _ => independentAnnealedLaw D 0) M.P
  simpa only [Function.comp_def, annealedTerminalCross, startEndTime_true] using
    h.continuous_comp hc

/-- Unconditional convergence of the hard-clipped terminal quadratic/cross
moment.  The limit remains an explicit bounded Brownian integral. -/
theorem tendsto_integral_realClip_annealedTerminalCross_of_ae_quenched
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    (U : ℝ≥0) (i j : Axis) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun T => ∫ z, realClip R (annealedTerminalCross sbar U T i j z)
      ∂independentAnnealedLaw D 0) atTop
      (𝓝 (∫ ω, realClip R (standardBrownianTerminalCross M U i j ω) ∂M.P)) :=
  tendsto_integral_realClip_of_tendstoInDistribution
    (tendstoInDistribution_annealedTerminalCross_of_ae_quenched
      D sbar M hquenched U i j) hR

/-- The standard Brownian terminal product integrates to the standard
covariance, including both diagonal entries and the off-diagonal zero. -/
theorem integral_standardBrownianTerminalCross
    (M : StandardPlanarBrownianModel) (U : ℝ≥0) (i j : Axis) :
    (∫ ω, standardBrownianTerminalCross M U i j ω ∂M.P) =
      if i = j then (U : ℝ) else 0 := by
  have hi := memLp_standardBrownian_coordinate M U i
  have hj := memLp_standardBrownian_coordinate M U j
  have hcov := M.isStandard.covariance i j U U
  rw [covariance_eq_sub hi hj, M.isStandard.mean i U, M.isStandard.mean j U] at hcov
  simpa only [standardBrownianTerminalCross, planarCoordinate_path_end, Pi.mul_apply,
    zero_mul, sub_zero, min_self] using hcov

/-- The unbounded annealed terminal product converges to the exact standard
Brownian covariance under the sole additional premise that the actual scalar
square-ice product family is uniformly integrable in `L¹`. -/
theorem tendsto_integral_annealedTerminalCross_of_uniformIntegrable
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    (U : ℝ≥0) (i j : Axis)
    (hUI : UniformIntegrable (fun T z => annealedTerminalCross sbar U T i j z) 1
      (independentAnnealedLaw D 0)) :
    Tendsto (fun T => ∫ z, annealedTerminalCross sbar U T i j z
      ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (U : ℝ) else 0)) := by
  have h := tendsto_integral_of_tendstoInDistribution_of_uniformIntegrable
    (tendstoInDistribution_annealedTerminalCross_of_ae_quenched
      D sbar M hquenched U i j) hUI
    (integrable_standardBrownianTerminalCross M U i j)
  rwa [integral_standardBrownianTerminalCross] at h

/-- A uniform second-moment bound on the actual cross product implies its
`L¹` uniform integrability.  On a diagonal this is a fourth-moment bound;
the Wave 77 terminal maximal-`L²` theorem does not assert it. -/
theorem uniformIntegrable_annealedTerminalCross_of_integral_norm_sq_le
    (D : StationaryModel) (sbar : ℝ → ℝ) (U : ℝ≥0) (i j : Axis)
    {S : ℝ} (hS : 0 ≤ S)
    (hsq : ∀ T, Integrable (fun z => ‖annealedTerminalCross sbar U T i j z‖ ^ 2)
      (independentAnnealedLaw D 0))
    (hbound : ∀ T, (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
      ∂independentAnnealedLaw D 0) ≤ S) :
    UniformIntegrable (fun T z => annealedTerminalCross sbar U T i j z) 1
      (independentAnnealedLaw D 0) :=
  SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2.uniformIntegrable_one_of_integral_norm_sq_le
    _ (fun T => stronglyMeasurable_annealedTerminalCross sbar U T i j) hsq hS hbound

/-- Covariance convergence under an explicit uniform second-moment bound on
the cross products themselves, rather than an assumed UI proof. -/
theorem tendsto_integral_annealedTerminalCross_of_integral_norm_sq_le
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    (U : ℝ≥0) (i j : Axis) {S : ℝ} (hS : 0 ≤ S)
    (hsq : ∀ T, Integrable (fun z => ‖annealedTerminalCross sbar U T i j z‖ ^ 2)
      (independentAnnealedLaw D 0))
    (hbound : ∀ T, (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
      ∂independentAnnealedLaw D 0) ≤ S) :
    Tendsto (fun T => ∫ z, annealedTerminalCross sbar U T i j z
      ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (U : ℝ) else 0)) :=
  tendsto_integral_annealedTerminalCross_of_uniformIntegrable D sbar M hquenched U i j
    (uniformIntegrable_annealedTerminalCross_of_integral_norm_sq_le
      D sbar U i j hS hsq hbound)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
