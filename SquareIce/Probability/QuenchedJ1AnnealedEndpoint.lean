import SquareIce.Probability.QuenchedJ1EndpointTransport
import SquareIce.Probability.ScaledSquareIceEvaluationMeasurability

/-!
# Annealed convergence of the two endpoint evaluations

The two endpoints of a bounded time interval are fixed by every `J₁` time
change. Thus their joint evaluation is continuous, and the finite-evaluation
measurability/mixture results apply without strong measurability of the actual
`CadlagInterval`-valued square-ice path. This file integrates those two facts:
AE quenched local `J₁` convergence implies annealed convergence in distribution
of the joint start/terminal vector. No interior evaluation, whole-path
annealing, bracket, covariance or tightness conclusion is made.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory
  BoundedContinuousFunction

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- The two-element time family consisting of the left and right endpoints.
`false` selects the start and `true` selects the terminal time. -/
def startEndTime (U : ℝ≥0) : Bool → Horizon U
  | false => horizonStart U
  | true => horizonEnd U

@[simp] lemma startEndTime_false (U : ℝ≥0) :
    startEndTime U false = horizonStart U := rfl

@[simp] lemma startEndTime_true (U : ℝ≥0) :
    startEndTime U true = horizonEnd U := rfl

/-- Joint evaluation at the two endpoints is continuous for bounded-horizon
`J₁`; equivalently, it is the finite vector of the two globally continuous
endpoint evaluations. -/
theorem continuous_eval_startEndTime {U : ℝ≥0} {E : Type*}
    [PseudoMetricSpace E] :
    Continuous (fun x : CadlagInterval U E => fun i => x (startEndTime U i)) := by
  apply continuous_pi
  intro i
  cases i
  · exact continuous_eval_start
  · exact continuous_eval_end

/-- Quenched local `J₁` convergence gives convergence of the explicit
`Bool`-indexed start/terminal vector. -/
theorem tendstoInDistribution_quenchedStartEndEvaluation_of_localJ1
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (start : Lattice) (U : ℝ≥0)
    (h : QuenchedLocalJ1Convergence D sbar M ω start) :
    TendstoInDistribution
      (fun T z => scaledSquareIceEvaluation U T (startEndTime U)
        (paperSpatialScale sbar T) start z) atTop
      (fun η i => M.path U η (startEndTime U i))
      (fun _ => independentQuenchedLaw ω start) M.P := by
  change TendstoInDistribution
    (fun T z i => scaledSquareIcePath U T (paperSpatialScale sbar T) start z
      (startEndTime U i)) atTop (fun η i => M.path U η (startEndTime U i))
    (fun _ => independentQuenchedLaw ω start) M.P
  simpa only [Function.comp_def] using
    (h U).continuous_comp continuous_eval_startEndTime

private lemma tendsto_quenched_startEndEvaluation_test
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (U : ℝ≥0)
    (f : (Bool → WithLp 2 (ℝ × ℝ)) →ᵇ ℝ)
    (h : QuenchedLocalJ1Convergence D sbar M ω 0) :
    Tendsto (fun T : ℝ≥0 => ∫ z,
      f (scaledSquareIceEvaluation U T (startEndTime U)
        (paperSpatialScale sbar T) 0 z) ∂independentQuenchedLaw ω 0) atTop
      (𝓝 (∫ b, f (fun i => M.path U b (startEndTime U i)) ∂M.P)) := by
  have hq := tendstoInDistribution_quenchedStartEndEvaluation_of_localJ1
    D sbar M ω 0 U h
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq.tendsto f
  have hmap (T : ℝ≥0) :
      (∫ x, f x ∂(independentQuenchedLaw ω 0).map
        (scaledSquareIceEvaluation U T (startEndTime U)
          (paperSpatialScale sbar T) 0)) =
        ∫ z, f (scaledSquareIceEvaluation U T (startEndTime U)
          (paperSpatialScale sbar T) 0 z) ∂independentQuenchedLaw ω 0 :=
    integral_map (hq.forall_aemeasurable T)
      f.continuous.stronglyMeasurable.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk] at ht
  simp_rw [hmap] at ht
  have hmeas : AEMeasurable (fun b i => M.path U b (startEndTime U i)) M.P :=
    continuous_eval_startEndTime.aemeasurable.comp_aemeasurable
      (M.aemeasurable_path U)
  have hlimit :
      (∫ x, f x ∂M.P.map (fun b i => M.path U b (startEndTime U i))) =
        ∫ b, f (fun i => M.path U b (startEndTime U i)) ∂M.P :=
    integral_map hmeas f.continuous.stronglyMeasurable.aestronglyMeasurable
  rwa [hlimit] at ht

/-- AE quenched local `J₁` convergence anneals to convergence in distribution
of the joint start/terminal vector. The actual path is measured only through
its two measurable coordinates: no `CadlagInterval`-valued strong-measurability
hypothesis is needed. -/
theorem tendstoInDistribution_annealedStartEndEvaluation_of_ae_quenched
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0) (U : ℝ≥0) :
    TendstoInDistribution
      (fun T z => scaledSquareIceEvaluation U T (startEndTime U)
        (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z)) atTop
      (fun b i => M.path U b (startEndTime U i))
      (fun _ => independentAnnealedLaw D 0) M.P := by
  have hmeas (T : ℝ≥0) : AEMeasurable
      (fun z => scaledSquareIceEvaluation U T (startEndTime U)
        (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z))
      (independentAnnealedLaw D 0) :=
    ((measurable_scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0).comp
        measurable_dropAnnealedEnvironment).aemeasurable
  have hlimit_meas : AEMeasurable
      (fun b i => M.path U b (startEndTime U i)) M.P :=
    continuous_eval_startEndTime.aemeasurable.comp_aemeasurable
      (M.aemeasurable_path U)
  refine ⟨hmeas, hlimit_meas, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let Φ : ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ := fun T z =>
    f (scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0 z)
  let L : ℝ := ∫ b, f (fun i => M.path U b (startEndTime U i)) ∂M.P
  have hΦ (T : ℝ≥0) : StronglyMeasurable (Φ T) :=
    f.continuous.stronglyMeasurable.comp_measurable
      (measurable_scaledSquareIceEvaluation U T (startEndTime U)
        (paperSpatialScale sbar T) 0)
  have houter (T : ℝ≥0) : AEStronglyMeasurable
      (fun ω => ∫ z, Φ T z ∂independentQuenchedLaw ω 0) D.π := by
    have hi := (hΦ T).integral_kernel (κ := quenchedClockSkeletonKernel 0)
    simpa only [quenchedClockSkeletonKernel_apply] using hi.aestronglyMeasurable
  have hbound (T : ℝ≥0) (ω : Environment) :
      ‖∫ z, Φ T z ∂independentQuenchedLaw ω 0‖ ≤ ‖f‖ := by
    calc
      ‖∫ z, Φ T z ∂independentQuenchedLaw ω 0‖ ≤
          ‖f‖ * (independentQuenchedLaw ω 0).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun z => f.norm_coe_le_norm _)
      _ = ‖f‖ := by simp
  have hdct : Tendsto (fun T : ℝ≥0 => ∫ ω, ∫ z, Φ T z
      ∂independentQuenchedLaw ω 0 ∂D.π) atTop (𝓝 L) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := D.π) (l := atTop) (F := fun T ω => ∫ z, Φ T z
        ∂independentQuenchedLaw ω 0) (f := fun _ : Environment => L)
      (fun _ => ‖f‖) (Eventually.of_forall houter)
      (Eventually.of_forall fun T => Eventually.of_forall (hbound T))
      (integrable_const ‖f‖) (by
        filter_upwards [hquenched] with ω hω
        exact tendsto_quenched_startEndEvaluation_test D sbar M ω U f hω)
    simpa [Φ, L] using ht
  have hmap (T : ℝ≥0) :
      (∫ x, f x ∂(independentAnnealedLaw D 0).map
        (fun z => scaledSquareIceEvaluation U T (startEndTime U)
          (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z))) =
        ∫ ω, ∫ z, Φ T z ∂independentQuenchedLaw ω 0 ∂D.π := by
    rw [integral_map (hmeas T) f.continuous.stronglyMeasurable.aestronglyMeasurable]
    exact integral_annealed_scaledEvaluation_test D sbar U T (startEndTime U) f
  simp only [ProbabilityMeasure.coe_mk]
  simp_rw [hmap]
  have hlimit : (∫ x, f x ∂M.P.map (fun b i => M.path U b (startEndTime U i))) = L :=
    integral_map hlimit_meas f.continuous.stronglyMeasurable.aestronglyMeasurable
  exact hdct.trans_eq (by rw [← hlimit])

end
end SquareIce.FullPlaneWalk.QuenchedJ1
