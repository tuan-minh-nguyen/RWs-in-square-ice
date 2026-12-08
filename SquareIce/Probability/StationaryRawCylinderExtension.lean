import SquareIce.Probability.RaySpinkaTranslationErgodicity
import SquareIce.Probability.QuadMaxEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Stationary raw-colouring cylinder extension

Sequence-independent finite reindexing and stationary cylinder extension.
No large-diamond/quad comparison, entropy, or Gibbs uniqueness is assumed.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.StationaryRawCylinderExtension

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.TranslationErgodicity
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

noncomputable section

variable {V A : Type*} [MeasurableSpace A]

/-- Precomposition by independent coordinate reflections on a raw field. -/
def rawAxisSign (sx sy : Bool) (c : Lattice → A) : Lattice → A :=
  fun v => c (axisSignPoint sx sy v)

lemma measurable_rawAxisSign (sx sy : Bool) :
    Measurable (rawAxisSign (A := A) sx sy) := by
  apply measurable_pi_lambda
  intro v
  exact measurable_pi_apply (axisSignPoint sx sy v)

/-- The raw axis-reflected law. -/
noncomputable def rawAxisSignLaw (sx sy : Bool)
    (π : ProbabilityMeasure (Lattice → A)) : ProbabilityMeasure (Lattice → A) :=
  π.map (measurable_rawAxisSign sx sy).aemeasurable

/-- Reindex a signed-square configuration as a positive-square configuration. -/
def positiveSquareReindex (N : ℕ) (sx sy : Bool)
    (f : ↥(signedBox N sx sy) → A) : ↥(positiveSquare N) → A :=
  fun v => f (signedBoxEquiv N sx sy v)

lemma measurable_positiveSquareReindex (N : ℕ) (sx sy : Bool) :
    Measurable (positiveSquareReindex (A := A) N sx sy) := by
  apply measurable_pi_lambda
  intro v
  exact measurable_pi_apply (signedBoxEquiv N sx sy v)

/-- Reindexing the raw signed-square marginal is exactly the positive-square
marginal of the raw axis-reflected law. -/
theorem map_signedBoxMarginal_positiveSquareReindex
    (π : ProbabilityMeasure (Lattice → A)) (N : ℕ) (sx sy : Bool) :
    (M7.FieldLaw.ambientMarginal π (signedBox N sx sy)).map
      (measurable_positiveSquareReindex N sx sy).aemeasurable =
    M7.FieldLaw.ambientMarginal (rawAxisSignLaw sx sy π) (positiveSquare N) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (positiveSquareReindex N sx sy)
      (Measure.map (signedBox N sx sy).restrict (π : Measure (Lattice → A))) =
    Measure.map (positiveSquare N).restrict
      (Measure.map (rawAxisSign sx sy) (π : Measure (Lattice → A)))
  rw [Measure.map_map (measurable_positiveSquareReindex N sx sy)
      (signedBox N sx sy).measurable_restrict,
    Measure.map_map (positiveSquare N).measurable_restrict
      (measurable_rawAxisSign sx sy)]
  congr 1

/-- Reflection covariance turns the preceding identity into a direct signed-
to-positive marginal formula. -/
theorem map_signedBoxMarginal_positiveSquareReindex_of_covariant
    (π : ProbabilityMeasure (Lattice → A)) (N : ℕ) (sx sy : Bool)
    (hcov : rawAxisSignLaw sx sy π = π) :
    (M7.FieldLaw.ambientMarginal π (signedBox N sx sy)).map
      (measurable_positiveSquareReindex N sx sy).aemeasurable =
    M7.FieldLaw.ambientMarginal π (positiveSquare N) := by
  rw [map_signedBoxMarginal_positiveSquareReindex, hcov]

/-- After signed-to-positive reindexing, every four-source signed observation
is the same raw translated observation, independently of the cell signs. -/
theorem positiveSquareReindex_quadSignedObservation (M N : ℕ) (hM : 0 < M)
    (i j : ℤ) (p : Vertex (2 * M)) (f : QuadSources M) (v : ↥(positiveSquare N)) :
    positiveSquareReindex N (cellSign i) (cellSign j)
      (quadSignedObservation M N hM i j p f) v =
      (quadReflectedColoring M hM f).1 (v.1 + phasePoint p) := by
  change (quadReflectedColoring M hM f).1
    (axisSignPoint (cellSign i) (cellSign j)
      ((signedBoxEquiv N (cellSign i) (cellSign j) v : ↥(signedBox N
        (cellSign i) (cellSign j))) : Lattice) + phasePoint p) = _
  have hv : (((signedBoxEquiv N (cellSign i) (cellSign j) v :
      ↥(signedBox N (cellSign i) (cellSign j))) : Lattice)) =
      axisSignPoint (cellSign i) (cellSign j) v.1 := rfl
  rw [hv, axisSignPoint_involutive]

/-- Restriction along an inclusion of finite coordinate sets. -/
def finsetRestrict {J P : Finset V} (hJP : (J : Set V) ⊆ (P : Set V)) :
    (↥P → A) → (↥J → A) :=
  fun f j => f ⟨j.1, hJP j.2⟩

lemma measurable_finsetRestrict {J P : Finset V}
    (hJP : (J : Set V) ⊆ (P : Set V)) :
    Measurable (finsetRestrict (A := A) hJP) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply (⟨j.1, hJP j.2⟩ : ↥P)

/-- Restriction compatibility for ambient finite marginals. -/
theorem ambientMarginal_map_finsetRestrict {J P : Finset V}
    (hJP : (J : Set V) ⊆ (P : Set V)) (π : ProbabilityMeasure (V → A)) :
    (M7.FieldLaw.ambientMarginal π P).map
      (measurable_finsetRestrict hJP).aemeasurable =
    M7.FieldLaw.ambientMarginal π J := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (finsetRestrict hJP)
      (Measure.map (P.restrict : (V → A) → (↥P → A)) (π : Measure (V → A))) =
    Measure.map (J.restrict : (V → A) → (↥J → A)) π
  rw [Measure.map_map (measurable_finsetRestrict hJP) P.measurable_restrict]
  congr 1

lemma ambientMarginal_eq_of_subset {J P : Finset V}
    (hJP : (J : Set V) ⊆ (P : Set V)) {π τ : ProbabilityMeasure (V → A)}
    (h : M7.FieldLaw.ambientMarginal π P = M7.FieldLaw.ambientMarginal τ P) :
    M7.FieldLaw.ambientMarginal π J = M7.FieldLaw.ambientMarginal τ J := by
  rw [← ambientMarginal_map_finsetRestrict hJP π,
    ← ambientMarginal_map_finsetRestrict hJP τ, h]

/-- Evaluating an ambient finite marginal on its base is evaluation of the
corresponding ambient cylinder. -/
lemma ambientMarginal_real_cylinder {J : Finset V}
    (π : ProbabilityMeasure (V → A)) (F : Set (↥J → A)) (hF : MeasurableSet F) :
    (M7.FieldLaw.ambientMarginal π J : Measure (↥J → A)).real F =
      (π : Measure (V → A)).real (cylinder J F) := by
  rw [M7.FieldLaw.ambientMarginal_toMeasure]
  exact map_measureReal_apply (Finset.measurable_restrict J) hF

/-- Stationarity on raw fields, in the same convention as native translation. -/
def RawStationary (π : ProbabilityMeasure (V → A)) [Add V] : Prop :=
  ∀ z, MeasurePreserving (fieldTranslate z) (π : Measure (V → A)) π

section ProperRawAdapters

/-- Raw reflection of a proper-colouring image is the raw image of the proper
reflection. -/
theorem rawAxisSignLaw_map_subtype_val (sx sy : Bool)
    (μ : ProbabilityMeasure ProperColoring) :
    rawAxisSignLaw sx sy (μ.map measurable_subtype_coe.aemeasurable) =
      (μ.map (measurable_axisSignColoring sx sy).aemeasurable).map
        measurable_subtype_coe.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (rawAxisSign sx sy)
      (Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
        (μ : Measure ProperColoring)) =
    Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
      (Measure.map (axisSignColoring sx sy) (μ : Measure ProperColoring))
  rw [Measure.map_map (measurable_rawAxisSign sx sy) measurable_subtype_coe,
    Measure.map_map measurable_subtype_coe (measurable_axisSignColoring sx sy)]
  congr 1

/-- Native proper stationarity induces stationarity of the raw image. -/
theorem rawStationary_map_subtype_val
    (μ : ProbabilityMeasure ProperColoring)
    (hstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) μ) :
    RawStationary (μ.map measurable_subtype_coe.aemeasurable) := by
  intro z
  refine ⟨measurable_fieldTranslate z, ?_⟩
  change Measure.map (fieldTranslate z)
      (Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
        (μ : Measure ProperColoring)) =
    Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3) μ
  rw [Measure.map_map (measurable_fieldTranslate z) measurable_subtype_coe]
  have hcomm : (fieldTranslate z) ∘
      (Subtype.val : ProperColoring → Lattice → ZMod 3) =
      (Subtype.val : ProperColoring → Lattice → ZMod 3) ∘
        nativeColorTranslate z := rfl
  rw [hcomm, ← Measure.map_map measurable_subtype_coe
    (measurable_nativeColorTranslate z), (hstat z).map_eq]

end ProperRawAdapters

section Lattice

/-- A finite lattice set has an integer translate contained in a positive
coordinate square. -/
lemma exists_translate_subset_positiveSquare (I : Finset Lattice) :
    ∃ (z : Lattice) (N : ℕ),
      ((translatedSupport z I : Finset Lattice) : Set Lattice) ⊆
        (positiveSquare N : Set Lattice) := by
  let R : ℕ := I.sup (fun v => v.1.natAbs + v.2.natAbs)
  let z : Lattice := ((R : ℤ), (R : ℤ))
  refine ⟨z, 2 * R, ?_⟩
  intro w hw
  change w ∈ translatedSupport z I at hw
  rw [mem_translatedSupport_iff] at hw
  obtain ⟨v, hvI, rfl⟩ := hw
  have hR : v.1.natAbs + v.2.natAbs ≤ R := by
    exact Finset.le_sup (f := fun v : Lattice => v.1.natAbs + v.2.natAbs) hvI
  have hxR : v.1.natAbs ≤ R := by omega
  have hyR : v.2.natAbs ≤ R := by omega
  have hxcast : ((v.1.natAbs : ℕ) : ℤ) ≤ (R : ℤ) := by exact_mod_cast hxR
  have hycast : ((v.2.natAbs : ℕ) : ℤ) ≤ (R : ℤ) := by exact_mod_cast hyR
  change v + z ∈ positiveSquare (2 * R)
  rw [mem_positiveSquare]
  dsimp [z]
  constructor <;> constructor <;> push_cast at * <;> omega

/-- Stationary raw laws are determined by their positive-square marginals. -/
theorem eq_of_rawStationary_of_ambientMarginal_positiveSquare
    {π τ : ProbabilityMeasure (Lattice → A)}
    (hπstat : RawStationary π) (hτstat : RawStationary τ)
    (hmarg : ∀ N : ℕ,
      M7.FieldLaw.ambientMarginal π (positiveSquare N) =
        M7.FieldLaw.ambientMarginal τ (positiveSquare N)) :
    π = τ := by
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite
    (measurableCylinders (fun _ : Lattice => A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hC
    apply (measureReal_eq_measureReal_iff).mp
    obtain ⟨z, N, hsub⟩ := exists_translate_subset_positiveSquare I
    have hJ := ambientMarginal_eq_of_subset hsub (hmarg N)
    have hreal := congrArg (fun ν : ProbabilityMeasure
        (↥(translatedSupport z I) → A) =>
      (ν : Measure (↥(translatedSupport z I) → A)).real
        (translatedCylinderBase z I E)) hJ
    rw [ambientMarginal_real_cylinder π _ (measurable_translatedCylinderBase z I hE),
      ambientMarginal_real_cylinder τ _ (measurable_translatedCylinderBase z I hE)] at hreal
    calc
      (π : Measure (Lattice → A)).real (cylinder I E) =
          (Measure.map (fieldTranslate z) (π : Measure (Lattice → A))).real
            (cylinder I E) := by rw [(hπstat z).map_eq]
      _ = (π : Measure (Lattice → A)).real
          (cylinder (translatedSupport z I) (translatedCylinderBase z I E)) := by
        rw [map_measureReal_apply (measurable_fieldTranslate z) (hE.cylinder I),
          preimage_fieldTranslate_cylinder]
      _ = (τ : Measure (Lattice → A)).real
          (cylinder (translatedSupport z I) (translatedCylinderBase z I E)) := hreal
      _ = (Measure.map (fieldTranslate z) (τ : Measure (Lattice → A))).real
          (cylinder I E) := by
        rw [map_measureReal_apply (measurable_fieldTranslate z) (hE.cylinder I),
          preimage_fieldTranslate_cylinder]
      _ = (τ : Measure (Lattice → A)).real (cylinder I E) := by
        rw [(hτstat z).map_eq]
  · simp

end Lattice

end

end SquareIce.RaySpinka.StationaryRawCylinderExtension
