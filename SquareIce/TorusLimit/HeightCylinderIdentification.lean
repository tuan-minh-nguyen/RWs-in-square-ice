import SquareIce.TorusLimit.CylinderUniquenessTransfer
import SquareIce.Components.Heights.HeightCylinderMeasurability
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Full-plane law identification by finite normalized-height cylinders

The normalized height is an exact deterministic coordinate system on actual
square-ice environments. Arrows are nearest-neighbour height differences and
heights are finite sums of arrows. Consequently finite height cylinders form
a clopen pi-system generating the genuine arrow-cylinder sigma-algebra.
Agreement of two probability laws on these cylinders therefore identifies the
laws; convergence of these fixed marginals identifies every weak cluster.

No Gibbs/DLR property, full-limit uniqueness, or DKKLM theorem is assumed.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The actual normalized full-plane height, regarded as all its integer
coordinates. -/
def normalizedHeightField (ω : Environment) : Lattice → ℤ := normalizedHeight ω

/-- Arrows reconstructed from an arbitrary integer height field by the exact
nearest-neighbour difference convention of `HeightRep`. -/
def arrowFieldOfHeightField (h : Lattice → ℤ) : Axis × Lattice → ℤ
  | (0, x) => h x - h (x - (0, 1))
  | (1, x) => h (x - (1, 0)) - h x

@[simp] lemma arrowFieldOfHeightField_normalizedHeightField (ω : Environment) :
    arrowFieldOfHeightField (normalizedHeightField ω) = arrowField ω := by
  funext q
  rcases q with ⟨i, x⟩
  fin_cases i
  · change normalizedHeight ω x - normalizedHeight ω (x - (0, 1)) = ω.omega1 x
    exact (normalizedHeight_rep ω x).1.symm
  · change normalizedHeight ω (x - (1, 0)) - normalizedHeight ω x = ω.omega2 x
    exact (normalizedHeight_rep ω x).2.symm

lemma measurable_arrowFieldOfHeightField : Measurable arrowFieldOfHeightField := by
  apply measurable_pi_lambda
  rintro ⟨i, x⟩
  fin_cases i
  · exact (measurable_pi_apply x).sub (measurable_pi_apply (x - (0, 1)))
  · exact (measurable_pi_apply (x - (1, 0))).sub (measurable_pi_apply x)

lemma continuous_normalizedHeightField : Continuous normalizedHeightField := by
  apply continuous_pi
  exact continuous_normalizedHeight_int

lemma measurable_normalizedHeightField : Measurable normalizedHeightField :=
  continuous_normalizedHeightField.measurable

/-- The height-coordinate sigma-algebra is exactly the original arrow-cylinder
sigma-algebra on `Environment`; this is not a new measurable-space choice. -/
lemma measurableSpace_eq_comap_normalizedHeightField :
    (inferInstance : MeasurableSpace Environment) =
      MeasurableSpace.comap normalizedHeightField inferInstance := by
  apply le_antisymm
  · have h : @Measurable Environment (Axis × Lattice → ℤ)
        (MeasurableSpace.comap normalizedHeightField inferInstance) inferInstance
        arrowField := by
      have heq : arrowField = arrowFieldOfHeightField ∘ normalizedHeightField := by
        funext ω
        exact (arrowFieldOfHeightField_normalizedHeightField ω).symm
      rw [heq]
      exact measurable_arrowFieldOfHeightField.comp (comap_measurable normalizedHeightField)
    exact h.comap_le
  · exact measurable_normalizedHeightField.comap_le

/-- Finite cylinders of the actual normalized full-plane height field. -/
def finiteHeightCylinders : Set (Set Environment) :=
  (Set.preimage normalizedHeightField) ''
    measurableCylinders (fun _ : Lattice => ℤ)

/-- Finite height cylinders generate precisely the original environment
sigma-algebra. -/
lemma generateFrom_finiteHeightCylinders :
    (inferInstance : MeasurableSpace Environment) =
      MeasurableSpace.generateFrom finiteHeightCylinders := by
  calc
    (inferInstance : MeasurableSpace Environment) =
        MeasurableSpace.comap normalizedHeightField inferInstance :=
      measurableSpace_eq_comap_normalizedHeightField
    _ = MeasurableSpace.comap normalizedHeightField
        (MeasurableSpace.generateFrom (measurableCylinders (fun _ : Lattice => ℤ))) := by
      rw [generateFrom_measurableCylinders]
    _ = MeasurableSpace.generateFrom finiteHeightCylinders := by
      rw [MeasurableSpace.comap_generateFrom]
      rfl

lemma isPiSystem_finiteHeightCylinders : IsPiSystem finiteHeightCylinders := by
  rintro A ⟨C, hC, rfl⟩ B ⟨D, hD, rfl⟩ _
  exact ⟨C ∩ D, inter_mem_measurableCylinders hC hD, Set.preimage_inter⟩

/-- Every fixed finite height cylinder is clopen in the actual compact
arrow-cylinder topology. -/
lemma isClopen_of_mem_finiteHeightCylinders {C : Set Environment}
    (hC : C ∈ finiteHeightCylinders) : IsClopen C := by
  rcases hC with ⟨D, hD, rfl⟩
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders D).mp hD
  have hr : Continuous (s.restrict : (Lattice → ℤ) → (∀ q : s, ℤ)) :=
    continuous_pi (fun q => continuous_apply (q : Lattice))
  exact ((isClopen_discrete S).preimage hr).preimage continuous_normalizedHeightField

/-- The previously introduced exact-height-assignment cylinders are members of
the generating finite-height pi-system. -/
lemma heightCylinder_mem_finiteHeightCylinders
    (s : Finset Lattice) (a : (↥s → ℤ)) :
    ComponentBandBridge.heightCylinder s a ∈ finiteHeightCylinders := by
  have hmem : (cylinder s ({a} : Set (↥s → ℤ)) : Set (Lattice → ℤ)) ∈
      measurableCylinders (fun _ : Lattice => ℤ) := by
    apply cylinder_mem_measurableCylinders
    exact MeasurableSet.of_discrete
  refine ⟨cylinder s ({a} : Set (↥s → ℤ)), hmem, ?_⟩
  ext ω
  simp only [Set.mem_preimage, mem_cylinder, Set.mem_singleton_iff,
    ComponentBandBridge.heightCylinder, Set.mem_ofPred_eq, normalizedHeightField]
  constructor
  · intro h x hx
    exact congrFun h ⟨x, hx⟩
  · intro h
    funext x
    exact h x.1 x.2

/-- Finite-dimensional laws of the actual normalized-height field. -/
noncomputable def heightMarginal (μ : Measure Environment) (I : Finset Lattice) :
    Measure (I → ℤ) :=
  μ.map (fun ω => I.restrict (normalizedHeightField ω))

lemma measurable_heightRestriction (I : Finset Lattice) :
    Measurable (fun ω => I.restrict (normalizedHeightField ω)) := by
  apply measurable_pi_lambda
  intro x
  exact (measurable_pi_apply x.1).comp measurable_normalizedHeightField

/-- Restriction coherence is automatic for the actual square-ice height field:
its finite-dimensional marginals form a projective measure family. -/
lemma isProjectiveMeasureFamily_heightMarginal (μ : Measure Environment) :
    IsProjectiveMeasureFamily (α := fun _ : Lattice => ℤ) (heightMarginal μ) := by
  intro I J hJI
  unfold heightMarginal
  rw [Measure.map_map (by measurability) (measurable_heightRestriction I)]
  simp only [Function.comp_def]
  congr 1

/-- The full-plane height pushforward is exactly the projective limit of its
finite-dimensional marginal family. -/
lemma isProjectiveLimit_normalizedHeightField_map (μ : Measure Environment) :
    IsProjectiveLimit (α := fun _ : Lattice => ℤ)
      (μ.map normalizedHeightField) (heightMarginal μ) := by
  intro I
  unfold heightMarginal
  rw [Measure.map_map (by measurability) measurable_normalizedHeightField]
  simp only [Function.comp_def]

/-- Two actual full-plane probability laws are equal once all their finite
normalized-height cylinders agree. -/
theorem probabilityMeasure_eq_of_finiteHeightCylinder_eq
    (μ ν : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteHeightCylinders,
      (μ : Measure Environment).real C = (ν : Measure Environment).real C) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite finiteHeightCylinders
    generateFrom_finiteHeightCylinders isPiSystem_finiteHeightCylinders ?_ ?_
  · intro C hC
    exact (measureReal_eq_measureReal_iff).mp (h C hC)
  · simp

/-- Equality of all finite-dimensional normalized-height laws identifies the
underlying full-plane square-ice probability measures themselves. -/
theorem probabilityMeasure_eq_of_heightMarginal_eq
    (μ ν : ProbabilityMeasure Environment)
    (h : ∀ I : Finset Lattice, heightMarginal (μ : Measure Environment) I =
      heightMarginal (ν : Measure Environment) I) :
    μ = ν := by
  apply probabilityMeasure_eq_of_finiteHeightCylinder_eq
  rintro C ⟨D, hD, rfl⟩
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders D).mp hD
  change (μ : Measure Environment).real
      ((fun ω => I.restrict (normalizedHeightField ω)) ⁻¹' S) =
    (ν : Measure Environment).real
      ((fun ω => I.restrict (normalizedHeightField ω)) ⁻¹' S)
  have hm := congrArg (fun ρ : Measure (I → ℤ) => ρ.real S) (h I)
  simpa only [heightMarginal, Measure.real_def,
    Measure.map_apply (measurable_heightRestriction I) hS] using hm

/-- On compact full-plane ice space, convergence of every fixed finite
height-cylinder probability implies weak convergence of the complete laws. -/
theorem tendsto_of_finiteHeightCylinder_tendsto
    {ι : Type*} {F : Filter ι} [IsCountablyGenerated F]
    (μ : ι → ProbabilityMeasure Environment) (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteHeightCylinders,
      Tendsto (fun i => (μ i : Measure Environment).real C) F
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto μ F (𝓝 π) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  obtain ⟨ψ, hψν, hψF⟩ := hν.exists_seq_tendsto
  apply probabilityMeasure_eq_of_finiteHeightCylinder_eq
  intro C hC
  have hweak' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψν)
    (BoundedContinuousFunction.indicator C (isClopen_of_mem_finiteHeightCylinders hC))
  have hweak : Tendsto (fun n => (μ (ψ n) : Measure Environment).real C) atTop
      (𝓝 ((ν : Measure Environment).real C)) := by
    simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
      Pi.one_apply, integral_indicator_one
        (isClopen_of_mem_finiteHeightCylinders hC).1.measurableSet] using hweak'
  exact tendsto_nhds_unique hweak ((h C hC).comp hψF)

/-- Cluster-wise form of height-law identification. -/
theorem tendsto_of_finiteHeightCylinder_cluster_eq
    {ι : Type*} {F : Filter ι} [IsCountablyGenerated F]
    (μ : ι → ProbabilityMeasure Environment) (π : ProbabilityMeasure Environment)
    (h : ∀ ν : ProbabilityMeasure Environment, MapClusterPt ν F μ →
      ∀ C ∈ finiteHeightCylinders,
        (ν : Measure Environment).real C = (π : Measure Environment).real C) :
    Tendsto μ F (𝓝 π) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  exact probabilityMeasure_eq_of_finiteHeightCylinder_eq ν π (h ν hν)

/-- Height-marginal criterion for the actual uniform positive-size torus
sequence; its hypotheses are the remaining DKKLM input. -/
theorem torus_tendsto_of_finiteHeightCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteHeightCylinders,
      Tendsto (fun n => (torusProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto torusProbability atTop (𝓝 π) :=
  tendsto_of_finiteHeightCylinder_tendsto torusProbability π h

/-- Height-marginal criterion for the actual DKKLM-balanced positive-even torus
sequence. -/
theorem balanced_tendsto_of_finiteHeightCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteHeightCylinders,
      Tendsto (fun n => (balancedProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto balancedProbability atTop (𝓝 π) :=
  tendsto_of_finiteHeightCylinder_tendsto balancedProbability π h

/-- Height-marginal criterion for the actual both-zero-winding positive-even
torus sequence. -/
theorem zeroWinding_tendsto_of_finiteHeightCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteHeightCylinders,
      Tendsto (fun n => (zeroWindingProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto zeroWindingProbability atTop (𝓝 π) :=
  tendsto_of_finiteHeightCylinder_tendsto zeroWindingProbability π h

end
end SquareIce.TorusLimit
