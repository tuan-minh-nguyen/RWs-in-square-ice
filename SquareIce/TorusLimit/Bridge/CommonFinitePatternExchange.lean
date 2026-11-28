import SquareIce.TorusLimit.Bridge.CommonLimitClient
import SquareIce.TorusLimit.FlatStarRemoteIndependence

/-!
# Transport of finite-pattern swaps to the common torus limit

A fixed clopen event has convergent mass under weak convergence. Consequently,
an eventual equality of two such masses on finite tori becomes an equality on
the limiting law. This file specializes that elementary transport to prescribed
finite arrow patterns on the raw rectangular limit and on the exact common-limit
model.

It also proves the map-level form: a fixed continuous full-plane transformation
which eventually preserves the finite torus laws preserves their weak limit.
The finite-volume premise is deliberately retained. No native bounded-component
flip is asserted to be continuous, no finite-volume native-flip law is invented,
and no crossing-tail or radius hypothesis is discharged here.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.FinitePatternExchange

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge

noncomputable section

/-- The event that the arrows on `S` have the prescribed values `a`. -/
def finiteArrowPattern (S : Finset (Axis × Lattice)) (a : S → ℤ) : Set Environment :=
  {ω | ∀ q : S, arrow q.1.1 ω q.1.2 = a q}

/-- A prescribed finite arrow pattern is one of the generating arrow cylinders. -/
theorem finiteArrowPattern_mem_finiteArrowCylinders
    (S : Finset (Axis × Lattice)) (a : S → ℤ) :
    finiteArrowPattern S a ∈ finiteArrowCylinders := by
  have hmem : (cylinder S ({a} : Set (S → ℤ)) : Set (Axis × Lattice → ℤ)) ∈
      measurableCylinders (fun _ : Axis × Lattice => ℤ) := by
    apply cylinder_mem_measurableCylinders
    exact MeasurableSet.of_discrete
  refine ⟨cylinder S ({a} : Set (S → ℤ)), hmem, ?_⟩
  ext ω
  simp only [Set.mem_preimage, mem_cylinder, Set.mem_singleton_iff,
    finiteArrowPattern, Set.mem_ofPred_eq]
  constructor
  · intro h q
    exact congrFun h q
  · intro h
    funext q
    exact h q

/-- Every prescribed finite arrow pattern is clopen in the cylinder topology. -/
theorem isClopen_finiteArrowPattern (S : Finset (Axis × Lattice)) (a : S → ℤ) :
    IsClopen (finiteArrowPattern S a) :=
  isClopen_of_mem_finiteArrowCylinders
    (finiteArrowPattern_mem_finiteArrowCylinders S a)

/-- Eventual clopen-mass equalities pass to every sequential weak limit. -/
theorem measureReal_eq_of_tendsto_of_eventually_eq
    {μ : ℕ → ProbabilityMeasure Environment} {π : ProbabilityMeasure Environment}
    (hlim : Tendsto μ atTop (𝓝 π)) {C D : Set Environment}
    (hC : IsClopen C) (hD : IsClopen D)
    (heq : ∀ᶠ k in atTop, (μ k : Measure Environment).real C =
      (μ k : Measure Environment).real D) :
    (π : Measure Environment).real C = (π : Measure Environment).real D := by
  exact tendsto_nhds_unique
    ((FlatStar.tendsto_measureReal_of_isClopen hlim hC).congr' heq)
    (FlatStar.tendsto_measureReal_of_isClopen hlim hD)

/-- Eventual invariance of the finite laws under one fixed continuous map passes
to their weak limit. -/
theorem measurePreserving_of_tendsto_of_eventually_map
    {μ : ℕ → ProbabilityMeasure Environment} {π : ProbabilityMeasure Environment}
    (hlim : Tendsto μ atTop (𝓝 π)) {T : Environment → Environment}
    (hT : Continuous T)
    (hmap : ∀ᶠ k in atTop,
      (μ k).map hT.measurable.aemeasurable = μ k) :
    MeasurePreserving T (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨hT.measurable, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ π hlim hT
  have heq := tendsto_nhds_unique (hm.congr' hmap) hlim
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- Eventual equalities of fixed clopen masses on the raw square tori pass to the
raw rectangular limit. -/
theorem rectangularLimit_measureReal_eq_of_eventually
    (H : RectangularTorusLimitInput) {C D : Set Environment}
    (hC : IsClopen C) (hD : IsClopen D)
    (heq : ∀ᶠ k in atTop, (torusProbability k : Measure Environment).real C =
      (torusProbability k : Measure Environment).real D) :
    (H.law : Measure Environment).real C = (H.law : Measure Environment).real D :=
  measureReal_eq_of_tendsto_of_eventually_eq H.torus_tendsto hC hD heq

/-- Eventual equalities of fixed clopen masses on both-zero-winding tori pass to
the exact common-limit law. -/
theorem commonLimit_measureReal_eq_of_eventually
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {C D : Set Environment} (hC : IsClopen C) (hD : IsClopen D)
    (heq : ∀ᶠ k in atTop, (zeroWindingProbability k : Measure Environment).real C =
      (zeroWindingProbability k : Measure Environment).real D) :
    (commonLimitCertificate H U).balancedPlaneLimit.model.π.real C =
      (commonLimitCertificate H U).balancedPlaneLimit.model.π.real D := by
  change (H.law : Measure Environment).real C = (H.law : Measure Environment).real D
  exact measureReal_eq_of_tendsto_of_eventually_eq
    (zeroWindingProbability_tendsto H U) hC hD heq

/-- The two prescribed finite-pattern masses agree on the raw rectangular limit
whenever their raw torus masses eventually agree. -/
theorem rectangularLimit_finiteArrowPattern_measureReal_eq
    (H : RectangularTorusLimitInput) (S : Finset (Axis × Lattice)) (a b : S → ℤ)
    (heq : ∀ᶠ k in atTop,
      (torusProbability k : Measure Environment).real (finiteArrowPattern S a) =
        (torusProbability k : Measure Environment).real (finiteArrowPattern S b)) :
    (H.law : Measure Environment).real (finiteArrowPattern S a) =
      (H.law : Measure Environment).real (finiteArrowPattern S b) :=
  rectangularLimit_measureReal_eq_of_eventually H
    (isClopen_finiteArrowPattern S a) (isClopen_finiteArrowPattern S b) heq

/-- The two prescribed finite-pattern masses agree on the exact common-limit
model whenever their both-zero-winding torus masses eventually agree. -/
theorem commonLimit_finiteArrowPattern_measureReal_eq
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (S : Finset (Axis × Lattice)) (a b : S → ℤ)
    (heq : ∀ᶠ k in atTop,
      (zeroWindingProbability k : Measure Environment).real (finiteArrowPattern S a) =
        (zeroWindingProbability k : Measure Environment).real (finiteArrowPattern S b)) :
    (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
        (finiteArrowPattern S a) =
      (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
        (finiteArrowPattern S b) :=
  commonLimit_measureReal_eq_of_eventually H U
    (isClopen_finiteArrowPattern S a) (isClopen_finiteArrowPattern S b) heq

/-- A fixed continuous finite-volume symmetry passes to the raw rectangular
limit. The eventual finite-volume invariance is the entire remaining swap input. -/
theorem measurePreserving_rectangularLimit_of_eventually
    (H : RectangularTorusLimitInput) {T : Environment → Environment}
    (hT : Continuous T)
    (hfin : ∀ᶠ k in atTop, MeasurePreserving T
      (torusProbability k : Measure Environment)
      (torusProbability k : Measure Environment)) :
    MeasurePreserving T (H.law : Measure Environment) (H.law : Measure Environment) := by
  apply measurePreserving_of_tendsto_of_eventually_map H.torus_tendsto hT
  filter_upwards [hfin] with k hk
  apply ProbabilityMeasure.toMeasure_injective
  exact hk.map_eq

/-- A fixed continuous both-zero-winding finite-volume symmetry passes to the
exact common-limit model. This is a map-level theorem, not a native-flip theorem. -/
theorem measurePreserving_commonLimit_of_eventually
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {T : Environment → Environment} (hT : Continuous T)
    (hfin : ∀ᶠ k in atTop, MeasurePreserving T
      (zeroWindingProbability k : Measure Environment)
      (zeroWindingProbability k : Measure Environment)) :
    MeasurePreserving T
      (commonLimitCertificate H U).balancedPlaneLimit.model.π
      (commonLimitCertificate H U).balancedPlaneLimit.model.π := by
  change MeasurePreserving T (H.law : Measure Environment) (H.law : Measure Environment)
  apply measurePreserving_of_tendsto_of_eventually_map
    (zeroWindingProbability_tendsto H U) hT
  filter_upwards [hfin] with k hk
  apply ProbabilityMeasure.toMeasure_injective
  exact hk.map_eq

end

end SquareIce.TorusLimit.CommonLimit.FinitePatternExchange
