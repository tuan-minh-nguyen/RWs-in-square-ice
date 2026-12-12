import SquareIce.Probability.Whitt.Brownian.Existence
import SquareIce.Probability.QuenchedJ1AnnealedEndpointMoments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1.BrownianClient

noncomputable section

open InfiniteVolume

/-- An everywhere-continuous representative of a real Brownian motion which
already has almost-surely continuous paths. Only the null set of bad sample
paths is replaced, by the identically zero path. -/
def continuousVersion {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact fun t ω => if Continuous (B · ω) then B t ω else 0

@[simp] theorem continuousVersion_apply_of_continuous {Ω : Type*}
    [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (B · ω)) (t : ℝ≥0) :
    continuousVersion B t ω = B t ω := by
  simp [continuousVersion, hω]

@[simp] theorem continuousVersion_apply_of_not_continuous {Ω : Type*}
    [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ¬ Continuous (B · ω)) (t : ℝ≥0) :
    continuousVersion B t ω = 0 := by
  simp [continuousVersion, hω]

theorem continuous_continuousVersion {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Continuous (continuousVersion B · ω) := by
  by_cases hω : Continuous (B · ω)
  · simpa only [continuousVersion_apply_of_continuous hω] using hω
  · simp only [continuousVersion_apply_of_not_continuous hω]
    exact continuous_const

/-- Every `IsBrownianReal` process has an everywhere-continuous representative
with exactly the same finite-dimensional Brownian laws. -/
theorem isBrownianReal_continuousVersion {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P) :
    IsBrownianReal (continuousVersion B) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.congr (fun t => by
    filter_upwards [hB.cont] with ω hω
    exact (continuousVersion_apply_of_continuous hω t).symm)
  cont := Eventually.of_forall (continuous_continuousVersion B)


/-- Two independent product copies of a real process, indexed by the two
planar axes. Axis zero uses the left factor and axis one the right factor. -/
def planarProductProcess {Ω T : Type*} [MeasurableSpace Ω]
    (B : T → Ω → ℝ) : Axis × T → Ω × Ω → ℝ :=
  fun p ω => if p.1 = 0 then B p.2 ω.1 else B p.2 ω.2

private lemma hasGaussianLaw_pullback {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {μ : Measure Ω} {ν : Measure Ω'} {Z : Ω' → Ω}
    (hZ : MeasurePreserving Z ν μ) {X : Ω → E} (hX : HasGaussianLaw X μ) :
    HasGaussianLaw (X ∘ Z) ν := by
  let _ : IsGaussian (μ.map X) := hX.isGaussian_map
  exact (((⟨hX.aemeasurable, rfl⟩ : HasLaw X (μ.map X) μ).comp
    hZ.hasLaw)).hasGaussianLaw

/-- Independent product copies of a Gaussian process are jointly Gaussian on
the union of their time axes. The proof couples arbitrary finite subsets,
not merely two one-time marginals. -/
theorem isGaussianProcess_planarProductProcess {Ω T : Type*}
    [MeasurableSpace Ω] {B : T → Ω → ℝ} {P : Measure Ω}
    (hB : IsGaussianProcess B P) :
    IsGaussianProcess (planarProductProcess B) (P.prod P) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  refine ⟨fun I => ?_⟩
  classical
  let S : Finset T := I.image Prod.snd
  let time (p : I) : S :=
    ⟨p.1.2, Finset.mem_image.mpr ⟨p.1, p.property, rfl⟩⟩
  let V (ω : Ω) : S → ℝ := S.restrict (B · ω)
  have hV : HasGaussianLaw V P := hB.hasGaussianLaw S
  have hleft : HasGaussianLaw (fun ω : Ω × Ω => V ω.1) (P.prod P) := by
    simpa only [Function.comp_def] using
      hasGaussianLaw_pullback (measurePreserving_fst (μ := P) (ν := P)) hV
  have hright : HasGaussianLaw (fun ω : Ω × Ω => V ω.2) (P.prod P) := by
    simpa only [Function.comp_def] using
      hasGaussianLaw_pullback (measurePreserving_snd (μ := P) (ν := P)) hV
  have hind : (fun ω : Ω × Ω => V ω.1) ⟂ᵢ[P.prod P] (fun ω => V ω.2) :=
    indepFun_prod₀ hV.aemeasurable hV.aemeasurable
  have hpair := IndepFun.hasGaussianLaw hleft hright hind
  let L : ((S → ℝ) × (S → ℝ)) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun p =>
      if p.1.1 = 0 then
        (ContinuousLinearMap.proj (time p)).comp
          (ContinuousLinearMap.fst ℝ (S → ℝ) (S → ℝ))
      else
        (ContinuousLinearMap.proj (time p)).comp
          (ContinuousLinearMap.snd ℝ (S → ℝ) (S → ℝ))
  apply (hpair.map L).congr
  filter_upwards with ω
  funext p
  by_cases hp : p.1.1 = 0 <;>
    simp [L, V, Finset.restrict_def, time, planarProductProcess, hp]


/-- The two product copies of an everywhere-continuous real Brownian version
form standard planar Brownian motion on their product probability space. -/
theorem isStandardPlanarBrownian_planarProductProcess {Ω : Type*}
    [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal B P) :
    IsStandardPlanarBrownian
      (fun i t => planarProductProcess (continuousVersion B) (i, t)) (P.prod P) := by
  let C := continuousVersion B
  have hC : IsBrownianReal C P := isBrownianReal_continuousVersion hB
  let _ : IsProbabilityMeasure P := hC.isGaussianProcess.isProbabilityMeasure
  refine
    { gaussian := isGaussianProcess_planarProductProcess hC.isGaussianProcess
      mean := ?_
      covariance := ?_
      cont := ?_ }
  · intro i t
    fin_cases i
    · have hlaw : HasLaw (fun ω : Ω × Ω => C t ω.1) (gaussianReal 0 t) (P.prod P) :=
        (hC.hasLaw_eval t).comp
          (measurePreserving_fst (μ := P) (ν := P)).hasLaw
      simpa [planarProductProcess, integral_id_gaussianReal] using hlaw.integral_eq
    · have hlaw : HasLaw (fun ω : Ω × Ω => C t ω.2) (gaussianReal 0 t) (P.prod P) :=
        (hC.hasLaw_eval t).comp
          (measurePreserving_snd (μ := P) (ν := P)).hasLaw
      simpa [planarProductProcess, integral_id_gaussianReal] using hlaw.integral_eq
  · intro i j s t
    fin_cases i <;> fin_cases j
    · have hc := (measurePreserving_fst (μ := P) (ν := P)).hasLaw.covariance_fun_comp
        (hC.aemeasurable s) (hC.aemeasurable t)
      change cov[fun ω : Ω × Ω => C s ω.1, fun ω => C t ω.1; P.prod P] =
        ((min s t : ℝ≥0) : ℝ)
      exact hc.trans (hC.covariance_eval s t)
    · have hind : (fun ω : Ω × Ω => C s ω.1) ⟂ᵢ[P.prod P] (fun ω => C t ω.2) :=
        indepFun_prod₀ (hC.aemeasurable s) (hC.aemeasurable t)
      have hleft : HasGaussianLaw (fun ω : Ω × Ω => C s ω.1) (P.prod P) := by
        simpa only [Function.comp_def] using hasGaussianLaw_pullback
          (measurePreserving_fst (μ := P) (ν := P))
          (hC.isGaussianProcess.hasGaussianLaw_eval s)
      have hright : HasGaussianLaw (fun ω : Ω × Ω => C t ω.2) (P.prod P) := by
        simpa only [Function.comp_def] using hasGaussianLaw_pullback
          (measurePreserving_snd (μ := P) (ν := P))
          (hC.isGaussianProcess.hasGaussianLaw_eval t)
      change cov[fun ω : Ω × Ω => C s ω.1, fun ω => C t ω.2; P.prod P] = 0
      exact hind.covariance_eq_zero hleft.memLp_two hright.memLp_two
    · have hind : (fun ω : Ω × Ω => C s ω.2) ⟂ᵢ[P.prod P] (fun ω => C t ω.1) := by
        have h := indepFun_prod₀ (μ := P) (ν := P)
          (hC.aemeasurable t) (hC.aemeasurable s)
        exact h.symm
      have hleft : HasGaussianLaw (fun ω : Ω × Ω => C s ω.2) (P.prod P) := by
        simpa only [Function.comp_def] using hasGaussianLaw_pullback
          (measurePreserving_snd (μ := P) (ν := P))
          (hC.isGaussianProcess.hasGaussianLaw_eval s)
      have hright : HasGaussianLaw (fun ω : Ω × Ω => C t ω.1) (P.prod P) := by
        simpa only [Function.comp_def] using hasGaussianLaw_pullback
          (measurePreserving_fst (μ := P) (ν := P))
          (hC.isGaussianProcess.hasGaussianLaw_eval t)
      change cov[fun ω : Ω × Ω => C s ω.2, fun ω => C t ω.1; P.prod P] = 0
      exact hind.covariance_eq_zero hleft.memLp_two hright.memLp_two
    · have hc := (measurePreserving_snd (μ := P) (ν := P)).hasLaw.covariance_fun_comp
        (hC.aemeasurable s) (hC.aemeasurable t)
      change cov[fun ω : Ω × Ω => C s ω.2, fun ω => C t ω.2; P.prod P] =
        ((min s t : ℝ≥0) : ℝ)
      exact hc.trans (hC.covariance_eval s t)
  · intro ω i
    fin_cases i
    · simpa [planarProductProcess] using continuous_continuousVersion B ω.1
    · simpa [planarProductProcess] using continuous_continuousVersion B ω.2


/-- A standard planar Brownian model on the product of two copies of any real
Brownian sample space. Unlike a one-point test structure, every evaluation has
the prescribed nondegenerate Gaussian law. -/
noncomputable def standardPlanarBrownianModelOfReal {Ω : Type}
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsBrownianReal B P) : StandardPlanarBrownianModel := by
  letI : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact
    { Ω := Ω × Ω
      P := P.prod P
      B := fun i t => planarProductProcess (continuousVersion B) (i, t)
      isStandard := isStandardPlanarBrownian_planarProductProcess hB }

/-- Each coordinate of the constructed planar model has the genuine real
Brownian one-time Gaussian law, including at positive times. -/
theorem hasLaw_standardPlanarBrownianModelOfReal_eval {Ω : Type}
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsBrownianReal B P) (i : Axis) (t : ℝ≥0) :
    HasLaw ((standardPlanarBrownianModelOfReal B P hB).B i t)
      (gaussianReal 0 t) (standardPlanarBrownianModelOfReal B P hB).P := by
  let C := continuousVersion B
  have hC : IsBrownianReal C P := isBrownianReal_continuousVersion hB
  let _ : IsProbabilityMeasure P := hC.isGaussianProcess.isProbabilityMeasure
  fin_cases i
  · exact (hC.hasLaw_eval t).comp
      (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  · exact (hC.hasLaw_eval t).comp
      (measurePreserving_snd (μ := P) (ν := P)).hasLaw

end
end SquareIce.FullPlaneWalk.QuenchedJ1.BrownianClient

open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.Whitt

/-- We construct the planar Brownian motion in the statement of the
martingale functional central limit theorem from two independent copies
of a real Brownian motion. -/
theorem exists_standardPlanarBrownianModel : Nonempty StandardPlanarBrownianModel := by
  obtain ⟨P, B, hB, -, -⟩ := Brownian.exists_isBrownianReal
  exact ⟨BrownianClient.standardPlanarBrownianModelOfReal B P hB⟩

end SquareIce.Whitt
