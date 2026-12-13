import SquareIce.Probability.J1.CorrectorRemoval
import SquareIce.Probability.Trajectories.ArrivalMeasurability

/-! # Corrector removal for strongly measurable paths

We apply the metric argument in `CorrectorRemoval` to the rescaled walk
using its strong measurability in the Skorokhod topology.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

set_option backward.isDefEq.respectTransparency.types false

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- We transfer convergence in distribution between strongly measurable paths. -/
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

/-- We remove the corrector under the quenched law on a bounded interval. -/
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
