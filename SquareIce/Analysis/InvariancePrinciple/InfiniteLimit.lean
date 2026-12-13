import SquareIce.Analysis.InvariancePrinciple.HalfLine
import SquareIce.Analysis.InvariancePrinciple.ProjectiveLimit

/-! # Convergence in law on the Skorokhod space of the half-line -/

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal Topology
open SquareIce.InfiniteVolume

namespace SquareIce.FullPlaneWalk.QuenchedJ1

/-- We compare the full paths using the closed-set inequality on each
integer horizon. No continuity assumption on the restrictions is required. -/
theorem tendstoInDistribution_infinitePath
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {Y : ℝ≥0 → Ω → InfinitePath} {W : Ξ → InfinitePath}
    (h : ∀ U : ℝ≥0, TendstoInDistribution
      (fun i z => InfinitePath.restrict U (Y i z)) atTop
      (fun z => InfinitePath.restrict U (W z)) (fun _ => μ) ν) :
    TendstoInDistribution Y atTop W (fun _ => μ) ν :=
  tendstoInDistribution_of_restrictions
    (F := fun n => CadlagInterval (n : ℝ≥0) (WithLp 2 (ℝ × ℝ)))
    (fun n => InfinitePath.restrict n) InfinitePath.eventually_notMem_closure_restrict
    (fun n => h n)

/-- The quenched and annealed limits on $D([0,∞),ℝ^2)$ with its $J_1$
topology, using one Brownian motion for both limits. -/
def InfiniteHorizonQIP (D : StationaryModel) (a : ℝ → ℝ) : Prop :=
  ∃ M : StandardPlanarBrownianModel,
    (∀ᵐ ω ∂D.π, TendstoInDistribution
      (fun (T : ℝ≥0) z => scaledInfinitePath T (a T) 0 z)
      atTop M.infinitePath (fun _ => independentQuenchedLaw ω 0) M.P) ∧
    TendstoInDistribution
      (fun (T : ℝ≥0) z => scaledInfinitePath T (a T) 0 (z.1, z.2.2))
      atTop M.infinitePath (fun _ => independentAnnealedLaw D 0) M.P

theorem infiniteHorizonQIP_of_qip {D : StationaryModel} {sbar : ℝ → ℝ}
    {a : ℝ → ℝ} (h : qip D sbar) (haT : ∀ T : ℝ≥0, paperSpatialScale sbar T = a T) :
    InfiniteHorizonQIP D a := by
  obtain ⟨M, hq, ha, _⟩ := h
  refine ⟨M, ?_, ?_⟩
  · filter_upwards [hq] with ω hω
    apply tendstoInDistribution_infinitePath
    intro U
    simpa only [restrict_scaledInfinitePath, restrict_infinitePath, haT] using hω U
  · apply tendstoInDistribution_infinitePath
    intro U
    simpa only [restrict_scaledInfinitePath, restrict_infinitePath, haT] using ha U

end SquareIce.FullPlaneWalk.QuenchedJ1
