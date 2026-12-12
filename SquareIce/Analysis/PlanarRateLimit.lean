import SquareIce.Analysis.PlanarRateComparison
import SquareIce.Analysis.PlanarUnpinnedCircuit
import SquareIce.Components.EvenTorusPlanarRadiusIndependence
import SquareIce.Probability.Section3ColoringLimit
import SquareIce.Probability.Section3ComponentEstimates
import SquareIce.TorusLimit.CommonLimitConstruction

/-! # Proposition 6.9 for the unrestricted rectangular torus limit

We apply the crossing and arm estimates of DKKLM, Lemma 19.1 and
Theorem 19.7, and the signed circuit bound of Corollary 16.6 and
Theorem 17.1(vi), on the same unpinned spin law. For local mixing we
retain the colouring limit and finite exploration estimates of Ray–Spinka
as in the proof of Proposition 3.12.
-/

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

/-- We derive the balanced limit, conditional sign law, local mixing and
the lower bound for opposite circuits for one and the same arrow law. -/
theorem exists_rectangular_rate_one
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
        0 < s ∧ ∃ L : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ C₀ * r * s ^ x ≤ v} L ∧
          let Q := smallSquare r (by positivity)
          let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
          let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) 1 one_pos i j ∂law D
          let u := (A 2 2)⁻¹
          let d := 2 * (A 0 0 * A 2 2 - 1)
          let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) 1 one_pos
            (Real.sqrt s)⁻¹ i j ∂law D
          ‖B - 1‖ ≤ C * Real.log r ^ (-a) ∧ |u / s - 1| + d ≤ C * Real.log r ^ (-a) := by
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
  exact exists_planar_rate_one plane S hS P hmix

end SquareIce.FiniteCell.ShortInterval
