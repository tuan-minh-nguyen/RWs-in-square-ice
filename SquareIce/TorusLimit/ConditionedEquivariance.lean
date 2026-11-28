import SquareIce.TorusLimit.CommonLimit.BoxEntropy

/-!
# Conditioning, equivariance, and the three actual torus families

The first two results are model-independent. Pushforward commutes with
conditioning when the target conditioning event has exactly the source event
as its preimage; no nondegeneracy hypothesis is needed. Specializing this to
an invariant event gives invariance of the conditioned measure.

The remaining declarations do not reprove stationarity. They convert the
existing `ProbabilityMeasure.map` identities for the actual raw, balanced, and
both-zero-winding torus laws into the `MeasurePreserving` form consumed by the
reviewed shifted-colouring and finite-box APIs.
-/

open scoped ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.ConditionedEquivariance

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinkaGeneralHeight

noncomputable section

/-- Pushforward commutes with conditioning on an exact preimage. The formula
also covers null and infinite conditioning events, because both sides are the
same explicitly scaled restriction. -/
theorem map_cond_of_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : f ⁻¹' t = s) :
    Measure.map f (μ[|s]) = (Measure.map f μ)[|t] := by
  ext u hu
  rw [Measure.map_apply hf hu, cond_apply hs, cond_apply ht,
    Measure.map_apply hf ht, Measure.map_apply hf (ht.inter hu)]
  have hset : f ⁻¹' (t ∩ u) = s ∩ f ⁻¹' u := by
    rw [Set.preimage_inter, hst]
  rw [hst, hset]

/-- A measurable transformation preserving both a measure and an event also
preserves the measure conditioned on that event. -/
theorem map_cond_invariant {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → α) (hf : Measurable f)
    (hmap : Measure.map f μ = μ) {s : Set α}
    (hs : MeasurableSet s) (hst : f ⁻¹' s = s) :
    Measure.map f (μ[|s]) = μ[|s] := by
  rw [map_cond_of_preimage μ f hf hs hs hst, hmap]

/-- Convert an equality of mapped `ProbabilityMeasure`s to the
`MeasurePreserving` statement used by the reviewed API. -/
theorem measurePreserving_of_probabilityMeasure_map_eq
    {α : Type*} [MeasurableSpace α] (μ : ProbabilityMeasure α) (f : α → α)
    (hf : Measurable f) (hmap : μ.map hf.aemeasurable = μ) :
    MeasurePreserving f (μ : Measure α) (μ : Measure α) := by
  exact ⟨hf, congrArg ProbabilityMeasure.toMeasure hmap⟩

/-- The raw finite torus law is stationary in `MeasurePreserving` form. -/
theorem torusProbability_measurePreserving_translate (n : ℕ) (z : Lattice) :
    MeasurePreserving (translate z)
      (torusProbability n : Measure Environment) (torusProbability n : Measure Environment) :=
  measurePreserving_of_probabilityMeasure_map_eq (torusProbability n) (translate z)
    (InfiniteVolume.measurable_translate z) (torusProbability_map_translate n z)

/-- The actual balanced positive-even torus law is stationary in
`MeasurePreserving` form. -/
theorem balancedProbability_measurePreserving_translate (k : ℕ) (z : Lattice) :
    MeasurePreserving (translate z)
      (balancedProbability k : Measure Environment)
      (balancedProbability k : Measure Environment) :=
  measurePreserving_of_probabilityMeasure_map_eq (balancedProbability k) (translate z)
    (InfiniteVolume.measurable_translate z) (balancedProbability_map_translate k z)

/-- The actual both-zero-winding positive-even torus law is stationary in
`MeasurePreserving` form. -/
theorem zeroWindingProbability_measurePreserving_translate (k : ℕ) (z : Lattice) :
    MeasurePreserving (translate z)
      (zeroWindingProbability k : Measure Environment)
      (zeroWindingProbability k : Measure Environment) :=
  measurePreserving_of_probabilityMeasure_map_eq (zeroWindingProbability k) (translate z)
    (InfiniteVolume.measurable_translate z) (zeroWindingProbability_map_translate k z)

/-- Native stationarity of the independently shifted raw torus colouring law. -/
theorem torusProbability_measurePreserving_nativeColorTranslate (n : ℕ) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw (torusProbability n) : Measure ProperColoring)
      (shiftedColoringLaw (torusProbability n) : Measure ProperColoring) :=
  measurePreserving_nativeColorTranslate_shiftedColoringLaw (torusProbability n) z
    (torusProbability_measurePreserving_translate n z)

/-- Native stationarity of the independently shifted balanced colouring law. -/
theorem balancedProbability_measurePreserving_nativeColorTranslate (k : ℕ) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw (balancedProbability k) : Measure ProperColoring)
      (shiftedColoringLaw (balancedProbability k) : Measure ProperColoring) :=
  measurePreserving_nativeColorTranslate_shiftedColoringLaw (balancedProbability k) z
    (balancedProbability_measurePreserving_translate k z)

/-- Native stationarity of the independently shifted both-zero-winding law. -/
theorem zeroWindingProbability_measurePreserving_nativeColorTranslate
    (k : ℕ) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw (zeroWindingProbability k) : Measure ProperColoring)
      (shiftedColoringLaw (zeroWindingProbability k) : Measure ProperColoring) :=
  measurePreserving_nativeColorTranslate_shiftedColoringLaw (zeroWindingProbability k) z
    (zeroWindingProbability_measurePreserving_translate k z)

/-- Every translated finite-box marginal of the shifted raw torus law is the
untranslated finite-box marginal. -/
theorem translatedBoxLaw_shifted_torusProbability (n zbox : ℕ) (z : Lattice) :
    translatedBoxLaw (shiftedColoringLaw (torusProbability n)) zbox z =
      boxLaw (shiftedColoringLaw (torusProbability n)) zbox :=
  translatedBoxLaw_eq_boxLaw_shiftedColoringLaw (torusProbability n) z
    (torusProbability_measurePreserving_translate n z) zbox

/-- Every translated finite-box marginal of the shifted balanced law is the
untranslated finite-box marginal. -/
theorem translatedBoxLaw_shifted_balancedProbability (k zbox : ℕ) (z : Lattice) :
    translatedBoxLaw (shiftedColoringLaw (balancedProbability k)) zbox z =
      boxLaw (shiftedColoringLaw (balancedProbability k)) zbox :=
  translatedBoxLaw_eq_boxLaw_shiftedColoringLaw (balancedProbability k) z
    (balancedProbability_measurePreserving_translate k z) zbox

/-- Every translated finite-box marginal of the shifted both-zero-winding law
is the untranslated finite-box marginal. -/
theorem translatedBoxLaw_shifted_zeroWindingProbability (k zbox : ℕ) (z : Lattice) :
    translatedBoxLaw (shiftedColoringLaw (zeroWindingProbability k)) zbox z =
      boxLaw (shiftedColoringLaw (zeroWindingProbability k)) zbox :=
  translatedBoxLaw_eq_boxLaw_shiftedColoringLaw (zeroWindingProbability k) z
    (zeroWindingProbability_measurePreserving_translate k z) zbox

end
end SquareIce.TorusLimit.ConditionedEquivariance
