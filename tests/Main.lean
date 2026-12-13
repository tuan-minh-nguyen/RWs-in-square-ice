import SquareIce.Analysis.PlanarLocalLimit
import SquareIce.TorusLimit.RectangularLimit

/-! We check Theorem 1.1 and Corollary 1.2 for the same deterministic scale
using the rectangular limit constructed from colouring uniqueness. -/

set_option autoImplicit false
set_option warningAsError true

#print axioms SquareIce.TorusLimit.Entropy.rect_log_count_lower
#print axioms SquareIce.TorusLimit.nonempty_rectangularTorusLimitInput
#print axioms SquareIce.TorusLimit.RectangularTorusLimitInput.of_maxEntropyColoringUniqueness
#print axioms SquareIce.RaySpinka.SelectedZero.flat_inter_le
#print axioms SquareIce.RaySpinka.SelectedZero.oneAnnulusEstimate_of_arm_bound
#print axioms SquareIce.RaySpinka.SelectedZero.corollary48
#print axioms SquareIce.RaySpinka.SelectedZero.heightTwoCrossing
#print axioms SquareIce.RaySpinka.SelectedZero.proposition41
#print axioms SquareIce.RaySpinka.ProtectedIteration.SourceProcess.exists_exploration_of_level_loops
#print axioms SquareIce.RaySpinka.ProtectedIteration.SourceProcess.exists_diamond_limit
#print axioms SquareIce.RaySpinka.ProtectedIteration.SourceProcess.diamondLimitStationary_of_level_loops
#print axioms SquareIce.RaySpinka.ProtectedIteration.SourceProcess.isMaxEntropyColoringLaw_diamond_limit
#print axioms SquareIce.Whitt.exists_standardPlanarBrownianModel
#print axioms SquareIce.FiniteCell.ShortInterval.whittPlanarFCLT
#print axioms SquareIce.FiniteCell.ShortInterval.rectangular_quenched_invariance_principle
#print axioms SquareIce.FiniteCell.ShortInterval.rectangular_annealed_second_moments

open Filter MeasureTheory Set
open SquareIce.FullPlaneWalk
open scoped NNReal Topology Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.RectangularTorusLimitInput (of_maxEntropyColoringUniqueness)
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
open SquareIce.OrderedRectangleCrossings
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarTransverseScale SquareIce.Analysis.RealPlanarSourceNormalization
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

variable (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)

variable
    {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hcross : ∀ (d : Fin 4) (a b w ℓ : ℝ), 2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
      ∀ m : ℕ, (planeSpinLaw (of_maxEntropyColoringUniqueness U).law : Measure PlaneSpinState)
        {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ} ≤
        ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw (of_maxEntropyColoringUniqueness U).law : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw (of_maxEntropyColoringUniqueness U).law : Measure PlaneSpinState) E)

include U hp hβ hcross harm

-- Theorem 1.1 and the covariance limit under the same hypotheses and normalisation.
example :
    let H := of_maxEntropyColoringUniqueness U
    let D := stationaryModelOfCluster H.law id
      (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ (a : ℝ → ℝ) (C : ℝ) (M : StandardPlanarBrownianModel), 1 < C ∧
      (∀ T : ℝ, 2 ≤ T → 0 < a T ∧
        C⁻¹ * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) ≤ a T ∧
        a T ≤ C * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ)) ∧
      (∀ᵐ ω ∂(H.law : Measure Environment), TendstoInDistribution
        (fun (T : ℝ≥0) z => scaledInfinitePath T (a T) 0 z)
        atTop M.infinitePath (fun _ => independentQuenchedLaw ω 0) M.P) ∧
      TendstoInDistribution
        (fun (T : ℝ≥0) z => scaledInfinitePath T (a T) 0 (z.1, z.2.2))
        atTop M.infinitePath (fun _ => independentAnnealedLaw D 0) M.P ∧
      ∀ i j, Tendsto (fun T : ℝ≥0 =>
        normalizedFullPlaneAnnealedSecondMomentEntry D 0 (a T) T i j)
        atTop (𝓝 (if i = j then 1 else 0)) := by
  intro H D
  obtain ⟨T₀, C, _, hC, hbnd, ⟨M, hq, ha⟩, ⟨_, _, _, hcov⟩⟩ :=
    rectangular_quenched_invariance_principle H U hp hβ hcross harm
  refine ⟨planarSpatialScale D T₀, C, M, hC, hbnd, hq, ha, ?_⟩
  intro i j
  simpa only [paperSpatialScale_planarAmplitude] using hcov i j

-- Corollary 1.2. We check the covariance and trace limits independently of Whitt’s theorem.
example :
    let H := of_maxEntropyColoringUniqueness U
    let D := stationaryModelOfCluster H.law id
      (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∀ T₀ : ℝ, NormalizedIdentityCovariance D (planarAmplitude D T₀) 0 ∧
      Tendsto (fun T : ℝ≥0 => (planarSpatialScale D T₀ T)⁻¹ ^ 2 *
        fullPlaneAnnealedSecondMoment D 0 (T : ℝ)) atTop (𝓝 2) :=
  (rectangular_annealed_second_moments (of_maxEntropyColoringUniqueness U)
    U hp hβ hcross harm).1

end SquareIce.FiniteCell.ShortInterval
