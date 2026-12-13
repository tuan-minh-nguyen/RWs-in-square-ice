import SquareIce.Analysis.Normalization.RateComparison
import SquareIce.Analysis.Circuits.UnpinnedCircuit
import SquareIce.Components.Radius.EvenTorusPlanarRadiusIndependence
import SquareIce.RaySpinka.Section3ColoringLimit
import SquareIce.Probability.Section3ComponentEstimates
import SquareIce.DKKLM.Annulus.TailFromCircuits

/-! # Proposition 6.9 for the unrestricted rectangular torus limit

Using the crossing estimate of DKKLM, Lemma 19.1, and the circuit
estimate of DCKMO, Theorem 1.4, we obtain both tails on the same unpinned
spin law. Taking the first arm threshold, we prove the signed circuit
bound used in Section 6 and the loop estimate of Proposition 3.12.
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
open SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication (DCKMOGeneratedDomainCircuitInput)
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarTransverseScale

namespace SquareIce.FiniteCell.ShortInterval

variable
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hDCKMO : DCKMOGeneratedDomainCircuitInput)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hDKKLM : ConditionalRectangleCrossingBound H.law p₀)

include U hDCKMO hp₀ hDKKLM

/-- The four inputs to the planar comparisons hold for the same rectangular limit. -/
theorem rectangular_section_six_inputs :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ plane : E1.BalancedPlaneLimit, plane.model = D ∧
      Nonempty (UnpinnedDKKLM.SourceInput plane.model
        (planeSpinLaw H.law : Measure PlaneSpinState) Prod.fst planeHeight) ∧
      CoherentE3Input plane.model ∧ Nonempty (OppositeCircuitBound plane.model) ∧
      RaySpinka.ConditionalLocalMixing plane.model := by
  intro D
  obtain ⟨p, β, hp, hβ, hcross, harm⟩ :=
    exists_rectangularLimit_unpinned_tails_of_dckmo_and_dkklm_crossings H U hDCKMO hp₀ hDKKLM
  have hbal := (balanced_zeroWinding_tendsto_of_evenTorus H.evenTorus_tendsto U).1
  have ht := measurePreserving_transpose_of_torus_cluster (φ := id) (π := H.law)
    (by simpa only [Function.comp_id] using H.torus_tendsto)
  let plane := E1.BalancedPlaneLimit.of_balancedLimit_and_transpose H.law hbal ht
  obtain ⟨hδ, hcircuit⟩ := signed_circuit_of_arm_bound H.law hβ harm
  let S := section3SourceInputOfDKKLM D hp hβ hcross (fun x r R hr hR hs m => by
    have ha := harm x r R hr hR hs m Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at ha
    exact ha)
  have hS := ComponentBandBridge.RealPlanarRadiusCutoff.coherentSigns_of_evenTorusLimit
    (D := D) H.evenTorus_tendsto
  let P := OppositeCircuitBound.of_unpinned (D := D) hδ hcircuit
  have hmix := conditionalLocalMixing_of_arm_bound H U hβ harm
  exact ⟨plane, rfl, ⟨S⟩, hS, ⟨P⟩, hmix⟩

/-- We derive the balanced limit, conditional sign law, local mixing and
the lower bound for opposite circuits for one and the same arrow law. -/
theorem exists_rectangular_rate_one :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ x : ℕ, 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      PlanarRateOne D x C C₀ a := by
  intro D
  obtain ⟨plane, he, ⟨S⟩, hS, ⟨P⟩, hmix⟩ := rectangular_section_six_inputs H U
    hDCKMO hp₀ hDKKLM
  rw [show D = plane.model from he.symm]
  exact exists_planar_rate_one plane S hS P hmix

end SquareIce.FiniteCell.ShortInterval
