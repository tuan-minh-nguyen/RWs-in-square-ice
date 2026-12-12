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
open SquareIce.Components SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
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

variable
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
          (planeSpinLaw H.law : Measure PlaneSpinState) (E ∩ planeAnnularCircuitEvent x a (2 * a) κ))

include U μ hμ hlim hN₀ hB hc hb hb₁ hexplore hp hβ hδ hcross harm hcircuit

/-- The four inputs to the planar comparisons hold for the same rectangular limit. -/
theorem rectangular_section_six_inputs :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ plane : E1.BalancedPlaneLimit, plane.model = D ∧
      Nonempty (UnpinnedDKKLM.SourceInput plane.model
        (planeSpinLaw H.law : Measure PlaneSpinState) Prod.fst planeHeight) ∧
      CoherentE3Input plane.model ∧ Nonempty (OppositeCircuitBound plane.model) ∧
      RaySpinka.ConditionalLocalMixing plane.model := by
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
  exact ⟨plane, rfl, ⟨S⟩, hS, ⟨P⟩, hmix⟩

/-- We derive the balanced limit, conditional sign law, local mixing and
the lower bound for opposite circuits for one and the same arrow law. -/
theorem exists_rectangular_rate_one :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ x : ℕ, 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      PlanarRateOne D x C C₀ a := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U μ hμ hlim
    hN₀ hB hc hb hb₁ hexplore hp hβ hδ hcross harm hcircuit
  rw [show D = plane.model from he.symm]
  exact exists_planar_rate_one plane S hS P hmix

end SquareIce.FiniteCell.ShortInterval
