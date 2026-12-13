import SquareIce.Probability.J1.EndpointTransport

/-!
# Bounded-horizon corrector removal in distribution

We compare the probabilities of a closed set and its closed ε-neighbourhood
and apply the portmanteau theorem. For the Skorokhod distance we then take
the identity time change to bound the correction by the uniform distance.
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

/-- For a closed set F, we bound the probability that Y belongs to F by
the probability that X lies within ε of F plus the outer measure of the
event that their distance is at least ε. -/
private theorem tendstoInDistribution_of_outer_distance
    {ι E Ω' Ω'' : Type*} {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ''] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {mE : MeasurableSpace E} [PseudoMetricSpace E]
    [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω'' → E} (Y : ι → Ω'' → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X l Z (fun _ => μ'') μ')
    (hXY : TendstoDistInMeasure μ'' Y X l)
    (hX : ∀ i, AEMeasurable (X i) μ'')
    (hY : ∀ i, AEMeasurable (Y i) μ'') :
    TendstoInDistribution Y l Z (fun _ => μ'') μ' := by
  refine ⟨hY, hXZ.aemeasurable_limit, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  change limsup (fun i => (μ''.map (Y i)) F) l ≤ (μ'.map Z) F
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := μ'.map Z)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  apply ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let G := Metric.cthickening ε F
  have hG : IsClosed G := Metric.isClosed_cthickening
  have hclosed : limsup (fun i => (μ''.map (X i)) G) l ≤ (μ'.map Z) G :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto hG
  have herr : Tendsto (fun i => μ'' {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hXY ε hε)
    rw [ENNReal.ofReal_zero] at h
    exact h.congr (fun i => ofReal_measureReal (measure_ne_top _ _))
  refine le_trans (limsup_le_limsup ?_)
    ((ENNReal.limsup_add_of_right_tendsto_zero herr _).le.trans hclosed)
  filter_upwards with i
  simp only [Pi.add_apply, Measure.map_apply_of_aemeasurable (hY i) hF.measurableSet,
    Measure.map_apply_of_aemeasurable (hX i) hG.measurableSet]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  by_cases h : ε ≤ dist (Y i ω) (X i ω)
  · exact Or.inr h
  · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ F hω
      (by rw [dist_comm]; exact (lt_of_not_ge h).le))

/-- Convergence under a negligible perturbation of two almost everywhere
strongly measurable maps. -/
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
  exact tendstoInDistribution_of_outer_distance Y Z hXZ hXY
    (fun i => (hXstrong i).aemeasurable) (fun i => (hYstrong i).aemeasurable)

/-- In a second-countable space we assume only almost everywhere measurability. -/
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
  exact tendstoInDistribution_of_outer_distance Y Z hXZ hXY hXZ.forall_aemeasurable hY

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

/-- Metric convergence in probability for the bounded Skorokhod distance. -/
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

/-- We transfer the limit of the corrected paths to the rescaled walk. -/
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

/-- We bound the Skorokhod distance by taking the identity time change. -/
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

/-- We remove the corrector on every bounded interval. -/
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
