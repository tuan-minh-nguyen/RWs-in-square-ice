import SquareIce.Probability.QuenchedJ1EndpointTransport

/-!
# Bounded-horizon corrector removal in distribution

A distributional limit is unchanged by a correction whose distance tends to
zero in probability. The first part proves this native Slutsky step for
random variables in a pseudo-metric space. The proof uses bounded Lipschitz
test functions and keeps the bad-distance event explicitly. No algebraic
structure is needed on the state space; second countability is required only
for measurability of pairwise distance and is an explicit hypothesis.

The second part applies this to the root's literal bounded-horizon `J₁`
metric. Its truncation at one makes all extended distances finite, so the
same topology has an ordinary pseudo-metric. Consequently a Brownian limit of
corrected paths, together with a quenched-in-probability path-distance bound
against the literal scaled square-ice path, yields the latter's Brownian
limit. The corrected FCLT, path measurability, and vanishing path correction
remain separate premises: no bracket, tightness, covariance, or `qip` theorem
is asserted here.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

set_option backward.isDefEq.respectTransparency.types false

namespace MeasureTheory

/-- Two random paths (or random variables) approach one another in probability
when every fixed positive distance threshold has asymptotically negligible
bad event. Unlike `TendstoInMeasure`, this compares two varying functions. -/
def TendstoDistInMeasure {ι E Ω : Type*} [PseudoMetricSpace E]
    {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : ι → Ω → E) (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun i => μ.real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0)

/-- **Metric Slutsky step.** A distributional limit can be transported across
an asymptotically negligible distance. The bad-set estimate is
`L*ε/2 + M*P(dist Y X ≥ ε/2)`, with the third term controlled by the given
distributional limit. Second countability makes the pairwise distance and all
splitting events measurable. -/
theorem tendstoInDistribution_of_tendstoDistInMeasure
    {ι E Ω' Ω'' : Type*} {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ''] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {mE : MeasurableSpace E} [PseudoMetricSpace E]
    [SecondCountableTopology E] [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω'' → E} (Y : ι → Ω'' → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X l Z (fun _ => μ'') μ')
    (hXY : TendstoDistInMeasure μ'' Y X l)
    (hY : ∀ i, AEMeasurable (Y i) μ'') :
    TendstoInDistribution Y l Z (fun _ => μ'') μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) μ'' := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n => ∫ ω, F ω ∂(μ''.map (Y n))) l
        (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    have hconst (x : E) : F x = F x₀ := by
      simpa using hF_lip x x₀
    simp_rw [hconst]
    simp only [integral_const, smul_eq_mul]
    have h_probY (n : ι) : IsProbabilityMeasure (μ''.map (Y n)) :=
      Measure.isProbabilityMeasure_map (hY n)
    have h_probZ : IsProbabilityMeasure (μ'.map Z) :=
      Measure.isProbabilityMeasure_map hZ
    simpa using! (tendsto_const_nhds :
      Tendsto (fun _ : ι => (μ'.map Z).real Set.univ • F x₀) l
        (𝓝 ((μ'.map Z).real Set.univ • F x₀)))
  · simp_rw [Metric.tendsto_nhds, Real.dist_eq]
    suffices ∀ ε > 0, ∀ᶠ n in l,
        |∫ ω, F ω ∂(μ''.map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
      intro ε hε
      convert! this (ε / L) (by positivity)
      field_simp
    intro ε hε
    have h_le n : |∫ ω, F ω ∂(μ''.map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
        ≤ L * (ε / 2) + M * μ''.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
          + |∫ ω, F ω ∂(μ''.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
      refine (abs_sub_le (∫ ω, F ω ∂(μ''.map (Y n)))
        (∫ ω, F ω ∂(μ''.map (X n))) (∫ ω, F ω ∂(μ'.map Z))).trans ?_
      gcongr
      have h_int_Y : Integrable (fun x => F (Y n x)) μ'' := by
        refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M)
          (ae_of_all _ fun a => ?_)
        specialize hF_bounded (Y n a) x₀
        rw [← sub_le_iff_le_add']
        exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
      have h_int_X : Integrable (fun x => F (X n x)) μ'' := by
        refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M)
          (ae_of_all _ fun a => ?_)
        specialize hF_bounded (X n a) x₀
        rw [← sub_le_iff_le_add']
        exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
      have h_int_sub : Integrable (fun a => ‖F (Y n a) - F (X n a)‖) μ'' := by
        rw [integrable_norm_iff (by fun_prop)]
        exact h_int_Y.sub h_int_X
      rw [integral_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop), ← integral_sub h_int_Y h_int_X,
        ← Real.norm_eq_abs]
      calc
        ‖∫ a, F (Y n a) - F (X n a) ∂μ''‖
            ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂μ'' :=
          norm_integral_le_integral_norm _
        _ = ∫ a in {x | dist (Y n x) (X n x) < ε / 2},
              ‖F (Y n a) - F (X n a)‖ ∂μ''
            + ∫ a in {x | ε / 2 ≤ dist (Y n x) (X n x)},
              ‖F (Y n a) - F (X n a)‖ ∂μ'' := by
          symm
          simp_rw [← not_lt]
          refine integral_add_compl₀ ?_ h_int_sub
          exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        _ ≤ ∫ _a in {x | dist (Y n x) (X n x) < ε / 2}, L * (ε / 2) ∂μ''
            + ∫ _a in {x | ε / 2 ≤ dist (Y n x) (X n x)}, M ∂μ'' := by
          gcongr ?_ + ?_
          · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const
              ?_ ?_
            · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
            · intro a ha
              rw [Real.norm_eq_abs, ← Real.dist_eq]
              exact (hF_lip.dist_le_mul _ _).trans
                (mul_le_mul_of_nonneg_left ha.le (by positivity))
          · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const
              fun a => ?_
            rw [← dist_eq_norm]
            convert! hF_bounded (Y n a) (X n a) using 1
        _ = L * (ε / 2) * μ''.real {x | dist (Y n x) (X n x) < ε / 2}
            + M * μ''.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]
          ring
        _ ≤ L * (ε / 2) + M * μ''.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)} := by
          rw [mul_assoc]
          gcongr
          grw [measureReal_le_one, mul_one]
    have h_tendsto : Tendsto
        (fun n => L * (ε / 2)
          + M * μ''.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
          + |∫ ω, F ω ∂(μ''.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) l
        (𝓝 (L * ε / 2)) := by
      suffices Tendsto
          (fun n => L * (ε / 2)
            + M * μ''.real {ω | ε / 2 ≤ dist (Y n ω) (X n ω)}
            + |∫ ω, F ω ∂(μ''.map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) l
          (𝓝 (L * ε / 2 + M * 0 + 0)) by simpa
      refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
      · rw [mul_div_assoc]
        exact tendsto_const_nhds
      · exact hXY (ε / 2) (by positivity)
      · replace hXZ := hXZ.tendsto
        simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ
        simpa [tendsto_iff_dist_tendsto_zero] using!
          hXZ F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
    have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
    filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using
      (h_le n).trans_lt hn

end MeasureTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- Every bounded `J₁` distance is at most one, using the identity time
change. This is the finiteness needed for an ordinary real-valued metric. -/
lemma j1EDist_le_one {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) : j1EDist x y ≤ 1 := by
  calc
    j1EDist x y ≤ distortion x y (OrderIso.refl _) := iInf_le _ _
    _ ≤ 1 := max_le
      (iSup_le fun t => boundedEDist_le_one _ _)
      (iSup_le fun t => boundedEDist_le_one _ _)

/-- The real-valued bounded `J₁` distance, before installing the associated
pseudo-metric structure locally. -/
def j1Dist {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) : ℝ := (j1EDist x y).toReal

lemma j1Dist_nonneg {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) : 0 ≤ j1Dist x y := ENNReal.toReal_nonneg

@[simp] lemma j1Dist_self {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) : j1Dist x x = 0 := by simp [j1Dist]

lemma j1Dist_le_one {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) : j1Dist x y ≤ 1 := by
  simpa only [j1Dist, ENNReal.toReal_one] using
    ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) (j1EDist_le_one x y)

/-- Remove a uniformly negligible bounded-`J₁` correction from a corrected
path convergence premise. `Y` is deliberately arbitrary here; the following
square-ice corollary instantiates it with the literal scaled path. -/
theorem tendstoInDistribution_j1_of_tendstoDistInMeasure
    {ι E Ω' Ω'' : Type*} {U : ℝ≥0} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω'' → CadlagInterval U E} (Y : ι → Ω'' → CadlagInterval U E)
    (Z : Ω' → CadlagInterval U E)
    (hsecond : SecondCountableTopology (CadlagInterval U E))
    (hXZ : TendstoInDistribution X l Z (fun _ => μ'') μ')
    (hXY : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i => μ''.real {ω | ε ≤ j1Dist (Y i ω) (X i ω)}) l (𝓝 0))
    (hY : ∀ i, AEMeasurable (Y i) μ'') :
    TendstoInDistribution Y l Z (fun _ => μ'') μ' := by
  let _ : PseudoMetricSpace (CadlagInterval U E) :=
    PseudoEMetricSpace.toPseudoMetricSpace
      (fun x y => ne_top_of_le_ne_top (by simp) (j1EDist_le_one x y))
  let _ : SecondCountableTopology (CadlagInterval U E) := hsecond
  apply tendstoInDistribution_of_tendstoDistInMeasure Y Z hXZ ?_ hY
  intro ε hε
  change Tendsto (fun i => μ''.real
    {ω | ε ≤ (j1EDist (Y i ω) (X i ω)).toReal}) l (𝓝 0)
  exact hXY ε hε

/-- **Conditional quenched corrector removal on one bounded horizon.**
If corrected paths have the Brownian limit and their actual `J₁` distance to
the literal scaled square-ice paths vanishes in quenched probability, then
those literal paths have the same limit. The paper's spatial scale and
physical-time acceleration are unchanged. Second countability is an explicit
topological premise, not inferred from covariance or path convergence. -/
theorem tendstoInDistribution_scaledSquareIcePath_of_corrected
    {Ω' : Type*} {U : ℝ≥0}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (sbar : ℝ → ℝ) (ω : Environment) (start : Lattice)
    (X : ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) →
      CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (Z : Ω' → CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (hsecond : SecondCountableTopology (CadlagInterval U (WithLp 2 (ℝ × ℝ))))
    (hXZ : TendstoInDistribution X atTop Z
      (fun _ => independentQuenchedLaw ω start) μ')
    (hY : ∀ T : ℝ≥0, AEMeasurable
      (scaledSquareIcePath U T (paperSpatialScale sbar T) start)
      (independentQuenchedLaw ω start))
    (hcor : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun T : ℝ≥0 => (independentQuenchedLaw ω start).real
        {z | ε ≤ j1Dist (scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
          (X T z)}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
      atTop Z (fun _ => independentQuenchedLaw ω start) μ' := by
  exact tendstoInDistribution_j1_of_tendstoDistInMeasure _ _ hsecond hXZ hcor hY

/-- The uniform path discrepancy obtained by using the identity time change.
It dominates `j1Dist` and is the natural conclusion of a spatial supremum
corrector estimate. -/
def identityPathDist {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) : ℝ :=
  (pathDistortion x y (OrderIso.refl _)).toReal

@[simp] lemma identityPathDist_self {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) : identityPathDist x x = 0 := by
  simp [identityPathDist, pathDistortion]

lemma pathDistortion_le_one {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) (e : TimeChange U) : pathDistortion x y e ≤ 1 :=
  iSup_le fun _ => boundedEDist_le_one _ _

lemma j1Dist_le_identityPathDist {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval U E) : j1Dist x y ≤ identityPathDist x y := by
  change (j1EDist x y).toReal ≤ (pathDistortion x y (OrderIso.refl _)).toReal
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top (by simp) (pathDistortion_le_one x y (OrderIso.refl _)))
  calc
    j1EDist x y ≤ distortion x y (OrderIso.refl _) := iInf_le _ _
    _ = pathDistortion x y (OrderIso.refl _) := by simp [distortion, timeDistortion]

/-- Identity-time uniform path correction is sufficient in the preceding
square-ice theorem; no time-change estimate is required from the corrector
bound itself. -/
theorem tendstoInDistribution_scaledSquareIcePath_of_identityCorrection
    {Ω' : Type*} {U : ℝ≥0}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (sbar : ℝ → ℝ) (ω : Environment) (start : Lattice)
    (X : ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) →
      CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (Z : Ω' → CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (hsecond : SecondCountableTopology (CadlagInterval U (WithLp 2 (ℝ × ℝ))))
    (hXZ : TendstoInDistribution X atTop Z
      (fun _ => independentQuenchedLaw ω start) μ')
    (hY : ∀ T : ℝ≥0, AEMeasurable
      (scaledSquareIcePath U T (paperSpatialScale sbar T) start)
      (independentQuenchedLaw ω start))
    (hcor : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun T : ℝ≥0 => (independentQuenchedLaw ω start).real
        {z | ε ≤ identityPathDist
          (scaledSquareIcePath U T (paperSpatialScale sbar T) start z) (X T z)})
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
      atTop Z (fun _ => independentQuenchedLaw ω start) μ' := by
  apply tendstoInDistribution_scaledSquareIcePath_of_corrected
    sbar ω start X Z hsecond hXZ hY
  intro ε hε
  refine squeeze_zero (fun T => measureReal_nonneg) (fun T => ?_) (hcor ε hε)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change ε ≤ j1Dist
    (scaledSquareIcePath U T (paperSpatialScale sbar T) start z) (X T z) at hz
  exact hz.trans (j1Dist_le_identityPathDist _ _)

/-- **All-horizons conditional quenched corrector removal.** The conclusion is
literally the root's `QuenchedLocalJ1Convergence`. The remaining corrected
whole-path Brownian premise is precisely where a Whitt FCLT application must
still supply both relative compactness/tightness and covariance/bracket
identification. This theorem supplies neither, and says nothing about the
annealed limit or normalized-covariance conjuncts of `qip`. -/
theorem quenchedLocalJ1Convergence_of_identityCorrection
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (start : Lattice)
    (X : (U : ℝ≥0) → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) →
      CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (hsecond : ∀ U : ℝ≥0,
      SecondCountableTopology (CadlagInterval U (WithLp 2 (ℝ × ℝ))))
    (hXZ : ∀ U : ℝ≥0, TendstoInDistribution (X U) atTop (M.path U)
      (fun _ => independentQuenchedLaw ω start) M.P)
    (hY : ∀ (U T : ℝ≥0), AEMeasurable
      (scaledSquareIcePath U T (paperSpatialScale sbar T) start)
      (independentQuenchedLaw ω start))
    (hcor : ∀ (U : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto
      (fun T : ℝ≥0 => (independentQuenchedLaw ω start).real
        {z | ε ≤ identityPathDist
          (scaledSquareIcePath U T (paperSpatialScale sbar T) start z) (X U T z)})
      atTop (𝓝 0)) :
    QuenchedLocalJ1Convergence D sbar M ω start := by
  intro U
  exact tendstoInDistribution_scaledSquareIcePath_of_identityCorrection
    sbar ω start (X U) (M.path U) (hsecond U) (hXZ U) (hY U) (hcor U)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
