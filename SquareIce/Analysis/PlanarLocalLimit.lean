import SquareIce.Analysis.PlanarLocalEstimates
import SquareIce.Analysis.PlanarRateLimit

/-! # Proposition 6.12 for the unrestricted rectangular torus limit -/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
open SquareIce.OrderedRectangleCrossings
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarTransverseScale

namespace SquareIce.FiniteCell.ShortInterval

/-- We use the same DKKLM and Ray–Spinka inputs as in Proposition 6.9.
We derive the local bounds on the rectangular limit without assuming
any moment or maximum estimate for the cell. -/
theorem exists_rectangular_local_estimates
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    {N₀ : ℕ} {B c b : ℝ} (hN₀ : 1 ≤ N₀) (hB : 1 ≤ B) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N N₀ B c b))
    {p β δ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β) (hδ : 0 < δ)
    (hcross : ∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
      ∀ m : ℕ, (planeSpinLaw H.law : Measure PlaneSpinState)
        {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ} ≤
        ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ), (planeSpinLaw H.law : Measure PlaneSpinState)
        {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)} ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)))
    (hcircuit : ∀ (x : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ E : Set PlaneSpinState,
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (2 * a))] E →
        ENNReal.ofReal δ * (planeSpinLaw H.law : Measure PlaneSpinState) E ≤
          (planeSpinLaw H.law : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ)) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ x : ℕ, 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy D r)
        1 ≤ s ∧ ∃ R : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ C₀ * r * s ^ x ≤ v} R ∧
          (r : ℝ) ≤ R ∧
          let U := smallSquare r (by positivity)
          let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
          let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) 1 one_pos
            (Real.sqrt s)⁻¹ i j ∂law D
          ‖B - 1‖ ≤ C * Real.log r ^ (-a) ∧
          ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 →
            PlanarLocalEstimates D (r := r) (by positivity) R s C (Real.log r ^ (-a)) p := by
  intro D
  have hbal := (balanced_zeroWinding_tendsto_of_evenTorus H.evenTorus_tendsto U).1
  have ht := measurePreserving_transpose_of_torus_cluster (φ := id) (π := H.law)
    (by simpa only [Function.comp_id] using H.torus_tendsto)
  let plane := E1.BalancedPlaneLimit.of_balancedLimit_and_transpose H.law hbal ht
  let S := section3SourceInputOfDKKLM D hp hβ hcross harm
  have hS := ComponentBandBridge.RealPlanarRadiusCutoff.coherentSigns_of_evenTorusLimit
    (D := D) H.evenTorus_tendsto
  let P := OppositeCircuitBound.of_unpinned (D := D) hδ hcircuit
  have hmix := conditionalLocalMixing_rectangularLimit H U μ hμ hlim hN₀ hB hc hb hb₁ hexplore
  exact exists_planar_local_estimates plane S hS P hmix

end SquareIce.FiniteCell.ShortInterval
