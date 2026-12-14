import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Topology.Compactness.CountablyCompact
import SquareIce.TorusLimit.EnvironmentCompact

/-!
# Weak convergence from finite arrow cylinders

Finite arrow cylinders are clopen and generate the measurable sets of the
compact space of square-ice configurations. We prove that convergence of
their probabilities determines weak convergence. The result applies to
the product filter for two side lengths tending independently to infinity.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The finite arrow-coordinate cylinders, pulled back to actual full-plane
ice environments.  Every set of integer values on the finitely many selected
coordinates is allowed. -/
def finiteArrowCylinders : Set (Set Environment) :=
  (Set.preimage arrowField) ''
    measurableCylinders (fun _ : Axis × Lattice => ℤ)

/-- The arrow field is continuous in the product of discrete integer
coordinates. -/
lemma continuous_arrowField_cylinder : Continuous (arrowField : Environment → _) := by
  apply continuous_pi
  intro q
  exact continuous_arrow q.1 q.2

/-- Finite arrow cylinders generate precisely the cylinder sigma-algebra from
`InfiniteVolume.Basic`; no larger, invented sigma-algebra is used. -/
lemma generateFrom_finiteArrowCylinders :
    (inferInstance : MeasurableSpace Environment) =
      MeasurableSpace.generateFrom finiteArrowCylinders := by
  change MeasurableSpace.comap arrowField MeasurableSpace.pi = _
  rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  rfl

/-- The finite arrow cylinders form a pi-system. -/
lemma isPiSystem_finiteArrowCylinders : IsPiSystem finiteArrowCylinders := by
  rintro A ⟨C, hC, rfl⟩ B ⟨D, hD, rfl⟩ _
  exact ⟨C ∩ D, inter_mem_measurableCylinders hC hD, Set.preimage_inter⟩

/-- Every fixed finite arrow cylinder is clopen in the genuine environment
cylinder topology. -/
lemma isClopen_of_mem_finiteArrowCylinders {C : Set Environment}
    (hC : C ∈ finiteArrowCylinders) : IsClopen C := by
  rcases hC with ⟨D, hD, rfl⟩
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders D).mp hD
  have hr : Continuous (s.restrict : ((Axis × Lattice) → ℤ) → (∀ q : s, ℤ)) :=
    continuous_pi (fun q => continuous_apply (q : Axis × Lattice))
  exact ((isClopen_discrete S).preimage hr).preimage continuous_arrowField_cylinder

/-- Two full-plane probability laws are equal as soon as they agree on the
actual finite arrow cylinders. -/
theorem probabilityMeasure_eq_of_finiteArrowCylinder_eq
    (μ ν : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      (μ : Measure Environment).real C = (ν : Measure Environment).real C) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite finiteArrowCylinders
    generateFrom_finiteArrowCylinders isPiSystem_finiteArrowCylinders ?_ ?_
  · intro C hC
    exact (measureReal_eq_measureReal_iff).mp (h C hC)
  · simp

/-- On the compact full-plane ice space, convergence of every fixed finite
arrow-cylinder probability implies full weak convergence.  The index filter
may, for example, be the product filter for two rectangle side lengths. -/
theorem tendsto_of_finiteArrowCylinder_tendsto
    {ι : Type*} {F : Filter ι} [IsCountablyGenerated F]
    (μ : ι → ProbabilityMeasure Environment) (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun i => (μ i : Measure Environment).real C) F
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto μ F (𝓝 π) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  obtain ⟨ψ, hψν, hψF⟩ := hν.exists_seq_tendsto
  apply probabilityMeasure_eq_of_finiteArrowCylinder_eq
  intro C hC
  have hweak' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψν)
    (BoundedContinuousFunction.indicator C (isClopen_of_mem_finiteArrowCylinders hC))
  have hweak : Tendsto (fun n => (μ (ψ n) : Measure Environment).real C) atTop
      (𝓝 ((ν : Measure Environment).real C)) := by
    simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
      Pi.one_apply, integral_indicator_one
        (isClopen_of_mem_finiteArrowCylinders hC).1.measurableSet] using hweak'
  exact tendsto_nhds_unique hweak ((h C hC).comp hψF)

/-- A cluster-wise version of the transfer theorem.  It isolates exactly the
agreement of cluster points on every fixed finite arrow cylinder. -/
theorem tendsto_of_finiteArrowCylinder_cluster_eq
    {ι : Type*} {F : Filter ι} [IsCountablyGenerated F]
    (μ : ι → ProbabilityMeasure Environment) (π : ProbabilityMeasure Environment)
    (h : ∀ ν : ProbabilityMeasure Environment, MapClusterPt ν F μ →
      ∀ C ∈ finiteArrowCylinders,
        (ν : Measure Environment).real C = (π : Measure Environment).real C) :
    Tendsto μ F (𝓝 π) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  exact probabilityMeasure_eq_of_finiteArrowCylinder_eq ν π (h ν hν)

/-- Product-filter form: this theorem imposes no square or bounded-aspect-ratio
hypothesis.  Its premise still concerns the *actual fixed* cylinder laws of
`μ (M,L)`, not an assertion that arbitrary rectangular limits exist. -/
theorem tendsto_atTop_prod_of_finiteArrowCylinder_tendsto
    (μ : ℕ × ℕ → ProbabilityMeasure Environment) (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun z => (μ z : Measure Environment).real C) (atTop ×ˢ atTop)
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto μ (atTop ×ˢ atTop) (𝓝 π) :=
  tendsto_of_finiteArrowCylinder_tendsto μ π h

end
end SquareIce.TorusLimit
