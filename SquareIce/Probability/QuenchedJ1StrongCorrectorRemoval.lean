import SquareIce.Probability.QuenchedJ1CorrectorRemoval
import SquareIce.Probability.ScaledSquareIceArrivalMeasurability

/-!
# Corrector removal without global second countability of the `J₁` space

The usual metric Slutsky argument needs measurability of pairwise distance,
not second countability of the whole path space. Strong measurability of the
two compared random functions proves precisely that pairwise-distance fact.
This file therefore removes the global `SecondCountableTopology` premise from
corrector removal while retaining the corrected distributional limit, the
vanishing correction distance and native strong-measurability requirements.
No correction estimate, bracket limit, tightness result or covariance claim is
supplied.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

set_option backward.isDefEq.respectTransparency.types false

namespace MeasureTheory

/-- Metric Slutsky transport using strong measurability of the two compared
maps. Unlike `tendstoInDistribution_of_tendstoDistInMeasure`, this theorem does
not require second countability of the state space. Strong measurability makes
`ω ↦ dist (Y i ω, X i ω)` measurable and hence legitimizes the good/bad event
split in the integral estimate. -/
theorem tendstoInDistribution_of_tendstoDistInMeasure_of_aestronglyMeasurable
    {ι E Ω' Ω'' : Type*} {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ''] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {mE : MeasurableSpace E} [PseudoMetricSpace E]
    [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω'' → E} (Y : ι → Ω'' → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X l Z (fun _ => μ'') μ')
    (hXY : TendstoDistInMeasure μ'' Y X l)
    (hXstrong : ∀ i, AEStronglyMeasurable (X i) μ'')
    (hYstrong : ∀ i, AEStronglyMeasurable (Y i) μ'') :
    TendstoInDistribution Y l Z (fun _ => μ'') μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hY : ∀ i, AEMeasurable (Y i) μ'' := fun i => (hYstrong i).aemeasurable
  have hdist (i : ι) : AEStronglyMeasurable
      (fun a => dist (Y i a) (X i a)) μ'' := (hYstrong i).dist (hXstrong i)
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
        refine Integrable.of_bound
          (hF_cont.comp_aestronglyMeasurable (hYstrong n)) (‖F x₀‖ + M)
          (ae_of_all _ fun a => ?_)
        specialize hF_bounded (Y n a) x₀
        rw [← sub_le_iff_le_add']
        exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
      have h_int_X : Integrable (fun x => F (X n x)) μ'' := by
        refine Integrable.of_bound
          (hF_cont.comp_aestronglyMeasurable (hXstrong n)) (‖F x₀‖ + M)
          (ae_of_all _ fun a => ?_)
        specialize hF_bounded (X n a) x₀
        rw [← sub_le_iff_le_add']
        exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
      have h_int_sub : Integrable (fun a => ‖F (Y n a) - F (X n a)‖) μ'' :=
        (h_int_Y.sub h_int_X).norm
      have hgood : NullMeasurableSet {a | dist (Y n a) (X n a) < ε / 2} μ'' :=
        nullMeasurableSet_lt (hdist n).aemeasurable aemeasurable_const
      rw [integral_map (hY n) (by fun_prop),
        integral_map (hXZ.forall_aemeasurable n) (by fun_prop),
        ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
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
          exact integral_add_compl₀ hgood h_int_sub
        _ ≤ ∫ _a in {x | dist (Y n x) (X n x) < ε / 2}, L * (ε / 2) ∂μ''
            + ∫ _a in {x | ε / 2 ≤ dist (Y n x) (X n x)}, M ∂μ'' := by
          gcongr ?_ + ?_
          · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const
              hgood ?_
            intro a ha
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

/-- Bounded-`J₁` Slutsky transport without second countability of the path
space. Both compared path maps are strongly measurable; their exact correction
vanishes in probability in the same real bounded distance used by the root. -/
theorem tendstoInDistribution_j1_of_tendstoDistInMeasure_of_aestronglyMeasurable
    {ι E Ω' Ω'' : Type*} {U : ℝ≥0} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω'' → CadlagInterval U E} (Y : ι → Ω'' → CadlagInterval U E)
    (Z : Ω' → CadlagInterval U E)
    (hXZ : TendstoInDistribution X l Z (fun _ => μ'') μ')
    (hXY : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun i => μ''.real {ω | ε ≤ j1Dist (Y i ω) (X i ω)}) l (𝓝 0))
    (hXstrong : ∀ i, AEStronglyMeasurable (X i) μ'')
    (hYstrong : ∀ i, AEStronglyMeasurable (Y i) μ'') :
    TendstoInDistribution Y l Z (fun _ => μ'') μ' := by
  let _ : PseudoMetricSpace (CadlagInterval U E) :=
    PseudoEMetricSpace.toPseudoMetricSpace
      (fun x y => ne_top_of_le_ne_top (by simp) (j1EDist_le_one x y))
  apply MeasureTheory.tendstoInDistribution_of_tendstoDistInMeasure_of_aestronglyMeasurable
    Y Z hXZ ?_ hXstrong hYstrong
  intro ε hε
  change Tendsto (fun i => μ''.real
    {ω | ε ≤ (j1EDist (Y i ω) (X i ω)).toReal}) l (𝓝 0)
  exact hXY ε hε

/-- Actual raw-path corrector removal with no second-countability or separate
raw-path measurability premise. The corrected maps must be strongly measurable
and have a Brownian (or other supplied) distributional limit, and their
identity-time uniform correction to the literal scaled square-ice paths must
vanish in probability. Those probabilistic inputs remain unchanged. -/
theorem tendstoInDistribution_scaledSquareIcePath_of_identityCorrection_of_aestronglyMeasurable
    {Ω' : Type*} {U : ℝ≥0}
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (sbar : ℝ → ℝ) (ω : Environment) (start : Lattice)
    (X : ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) →
      CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (Z : Ω' → CadlagInterval U (WithLp 2 (ℝ × ℝ)))
    (hXZ : TendstoInDistribution X atTop Z
      (fun _ => independentQuenchedLaw ω start) μ')
    (hXstrong : ∀ T : ℝ≥0, AEStronglyMeasurable (X T)
      (independentQuenchedLaw ω start))
    (hcor : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun T : ℝ≥0 => (independentQuenchedLaw ω start).real
        {z | ε ≤ identityPathDist
          (scaledSquareIcePath U T (paperSpatialScale sbar T) start z) (X T z)})
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
      atTop Z (fun _ => independentQuenchedLaw ω start) μ' := by
  refine tendstoInDistribution_j1_of_tendstoDistInMeasure_of_aestronglyMeasurable
    (Y := fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
    (X := X) Z hXZ ?_ hXstrong (fun T =>
      (stronglyMeasurable_scaledSquareIcePath U T
        (paperSpatialScale sbar T) start).aestronglyMeasurable)
  intro ε hε
  refine squeeze_zero (fun T => measureReal_nonneg) (fun T => ?_) (hcor ε hε)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change ε ≤ j1Dist
    (scaledSquareIcePath U T (paperSpatialScale sbar T) start z) (X T z) at hz
  exact hz.trans (j1Dist_le_identityPathDist _ _)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
