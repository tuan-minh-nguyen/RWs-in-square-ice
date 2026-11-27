import SquareIce.Components.DihedralCellAveraging
import SquareIce.Components.AEPhaseCellTranspose
import SquareIce.Components.AEMeanCellDuality

/-!
# Fourfold AE mean-cell scalarity, cancellation, and duality

This module completes the four-observable AE argument on one common response
orbit.  Spatial reflection and transposition act on the face observable,
height reversal acts on the environment, and all four responses use the same
weighted cell and the same integrated law.  The original marked representative
is not identified with its transpose.

The concrete client law is the reversal extension of the existing full
 dihedral average.  The unaugmented sixteen-sample defect orbit is not claimed
to be transpose invariant.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEFourfoldMeanCell

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open TorusLimit

noncomputable section

local instance aeFourfoldNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance aeFourfoldNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance aeFourfoldOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private lemma reflect_reverse_commute (ω : Environment) :
    reflectEnvironment (SquareIce.reverse ω) =
      SquareIce.reverse (reflectEnvironment ω) := by
  apply Environment.ext <;> funext x <;>
    simp [reflectEnvironment, SquareIce.reverse, reflectPoint]

private lemma transpose_reverse_commute (ω : Environment) :
    transposeEnvironment (SquareIce.reverse ω) =
      SquareIce.reverse (transposeEnvironment ω) := by
  apply Environment.ext <;> funext x <;>
    simp [transposeEnvironment, SquareIce.reverse]

/-- Add height reversal to any environment law, with weight one half on the
original law.  No invariance of the input law is assumed. -/
noncomputable def reversalAverage (μ : Measure Environment) : Measure Environment :=
  (2 : ℝ≥0∞)⁻¹ • (μ + Measure.map SquareIce.reverse μ)

lemma map_reverse_reversalAverage (μ : Measure Environment) :
    Measure.map SquareIce.reverse (reversalAverage μ) = reversalAverage μ := by
  unfold reversalAverage
  rw [Measure.map_smul, Measure.map_add _ _ InfiniteVolume.measurable_reverse,
    Measure.map_map InfiniteVolume.measurable_reverse InfiniteVolume.measurable_reverse]
  simp only [Function.comp_def, SquareIce.reverse_reverse]
  have hid : (fun x : Environment => x) = id := rfl
  rw [hid, Measure.map_id, add_comm]

lemma measurePreserving_reverse_reversalAverage (μ : Measure Environment) :
    MeasurePreserving SquareIce.reverse (reversalAverage μ) (reversalAverage μ) :=
  ⟨InfiniteVolume.measurable_reverse, map_reverse_reversalAverage μ⟩

private lemma map_reversalAverage_of_commute {f : Environment → Environment}
    (hf : Measurable f)
    (hcomm : ∀ ω, f (SquareIce.reverse ω) = SquareIce.reverse (f ω))
    {μ : Measure Environment} (hmap : Measure.map f μ = μ) :
    Measure.map f (reversalAverage μ) = reversalAverage μ := by
  unfold reversalAverage
  rw [Measure.map_smul, Measure.map_add _ _ hf,
    Measure.map_map hf InfiniteVolume.measurable_reverse]
  have hcomp : Measure.map (f ∘ SquareIce.reverse) μ =
      Measure.map (SquareIce.reverse ∘ f) μ := by
    congr 1
    funext ω
    exact hcomm ω
  rw [hcomp, ← Measure.map_map InfiniteVolume.measurable_reverse hf, hmap]

instance reversalAverage_isProbability (μ : Measure Environment)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (reversalAverage μ) := by
  have hm : Measure.map SquareIce.reverse μ Set.univ = 1 := by
    rw [Measure.map_apply InfiniteVolume.measurable_reverse MeasurableSet.univ]
    simp
  constructor
  simp [reversalAverage, hm]
  calc
    _ = 2 * (2 : ℝ≥0∞)⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The concrete law is invariant under all three native involutions. -/
noncomputable def finiteOrbitSymmetricLaw : Measure Environment :=
  reversalAverage finiteOrbitDihedralLaw

instance finiteOrbitSymmetricLaw_isProbability :
    IsProbabilityMeasure finiteOrbitSymmetricLaw := by
  unfold finiteOrbitSymmetricLaw
  infer_instance

lemma measurePreserving_reverse_finiteOrbitSymmetricLaw :
    MeasurePreserving SquareIce.reverse finiteOrbitSymmetricLaw
      finiteOrbitSymmetricLaw :=
  measurePreserving_reverse_reversalAverage _

lemma measurePreserving_reflect_finiteOrbitSymmetricLaw :
    MeasurePreserving reflectEnvironment finiteOrbitSymmetricLaw
      finiteOrbitSymmetricLaw := by
  refine ⟨measurable_reflectEnvironment, ?_⟩
  exact map_reversalAverage_of_commute measurable_reflectEnvironment
    reflect_reverse_commute (map_reflect_dihedralAverage _)

lemma measurePreserving_transpose_finiteOrbitSymmetricLaw :
    MeasurePreserving transposeEnvironment finiteOrbitSymmetricLaw
      finiteOrbitSymmetricLaw := by
  refine ⟨measurable_transposeEnvironment, ?_⟩
  exact map_reversalAverage_of_commute measurable_transposeEnvironment
    transpose_reverse_commute (map_transpose_dihedralAverage _)

/-- The coordinate-level transpose used in the four-observable orbit is the
same observable as the explicitly seed-mapped, phase-reanchored AE transpose
whenever the latter's data-law invariance is available. -/
theorem transpose_phaseObservable_eq_phaseTransposedData {D : StationaryModel}
    {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) :
    transposeObservable (phaseObservable B σ) =
      phaseObservable (B.phaseTransposedData htransData σ) σ := by
  funext x ω
  exact (B.phaseValue_phaseTransposedData htransData σ x ω).symm

/-- Pointwise finite range and measurability are exactly what the fixed-cell
integrability proof needs; no covariance or symmetry is included here. -/
private def LocallyFiniteRange (H : FaceObservable) : Prop :=
  (∀ x, (Set.range (fun ω => H x ω)).Finite) ∧
    (∀ x, Measurable (fun ω => H x ω))

private lemma phaseObservable_locallyFiniteRange {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase) :
    LocallyFiniteRange (phaseObservable B σ) := by
  exact ⟨fun x => AEMeanCell.finite_range_phaseValue B σ x,
    fun x => B.measurable_phaseValue σ x⟩

private lemma reflectObservable_locallyFiniteRange {H : FaceObservable}
    (hH : LocallyFiniteRange H) :
    LocallyFiniteRange (reflectObservable H) := by
  constructor
  · intro x
    apply (hH.1 (reflectPoint x)).subset
    rintro _ ⟨ω, rfl⟩
    exact ⟨reflectEnvironment ω, rfl⟩
  · intro x
    exact (hH.2 (reflectPoint x)).comp measurable_reflectEnvironment

private lemma transposeObservable_locallyFiniteRange {H : FaceObservable}
    (hH : LocallyFiniteRange H) :
    LocallyFiniteRange (transposeObservable H) := by
  constructor
  · intro x
    apply ((hH.1 (swapPoint x)).image (fun r : ℝ => -r)).subset
    rintro _ ⟨ω, rfl⟩
    exact ⟨H (swapPoint x) (transposeEnvironment ω),
      ⟨transposeEnvironment ω, rfl⟩, rfl⟩
  · intro x
    exact ((hH.2 (swapPoint x)).comp measurable_transposeEnvironment).neg

private noncomputable def observableCellDataFixedMap (H : FaceObservable)
    (hH : LocallyFiniteRange H) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Rect.Face U → ℝ) where
  toFun := fun ω => cellFaceData U θ x (fun y => H y ω)
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    exact hH.2 _
  finite_range := by
    let y : Rect.Face U → Lattice := fun f =>
      cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))
    let t : Rect.Face U → Set ℝ := fun f =>
      Set.range (fun ω => H (y f) ω)
    apply (Set.Finite.pi (t := t) (fun f => hH.1 (y f))).subset
    rintro _ ⟨ω, rfl⟩
    intro f _hf
    exact ⟨ω, rfl⟩

private theorem integrable_observableCoarse_quadratic (H : FaceObservable)
    (hH : LocallyFiniteRange H) {μ : Measure Environment} [IsFiniteMeasure μ]
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (P : Datum2) :
    Integrable (fun ω => inner ℝ P (observableCoarse H U ν hν θ x ω P)) μ := by
  exact (observableCellDataFixedMap H hH U θ x).integrable_comp (fun g =>
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))

private theorem integrable_offset_observableCoarse_quadratic (H : FaceObservable)
    {μ : Measure Environment} [IsFiniteMeasure μ]
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) (P : Datum2) :
    Integrable (fun θ => ∫ ω, inner ℝ P
      (observableCoarse H U ν hν θ x ω P) ∂μ) (offsetLaw U) :=
  Integrable.of_finite

private theorem centreResponse_young_of_locallyFiniteRange (H : FaceObservable)
    (hH : LocallyFiniteRange H) (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      centreResponse μ H hN ν hν P P + centreResponse μ H hN ν hν Q Q := by
  have hP (θ : GridOffset (squareRect N hN)) :=
    integrable_observableCoarse_quadratic H hH (μ := μ)
      (squareRect N hN) ν hν θ 0 P
  have hQ (θ : GridOffset (squareRect N hN)) :=
    integrable_observableCoarse_quadratic H hH (μ := μ)
      (squareRect N hN) ν hν θ 0 Q
  have hPout := integrable_offset_observableCoarse_quadratic H (μ := μ)
    (squareRect N hN) ν hν (x := 0) P
  have hQout := integrable_offset_observableCoarse_quadratic H (μ := μ)
    (squareRect N hN) ν hν (x := 0) Q
  have hθ (θ : GridOffset (squareRect N hN)) :
      2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
        (∫ ω, inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ 0 ω P) ∂μ) +
          ∫ ω, inner ℝ Q (observableCoarse H (squareRect N hN) ν hν θ 0 ω Q) ∂μ := by
    exact CelisoDuality.integral_cellCoarse_young (squareRect N hN)
      (fun ω => cellFaceData (squareRect N hN) θ 0 (fun y => H y ω))
      ν hν P Q (hP θ) (hQ θ)
  have hi := integral_mono_ae
    (f := fun _ : GridOffset (squareRect N hN) =>
      2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q))
    (g := fun θ =>
      (∫ ω, inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ 0 ω P) ∂μ) +
        ∫ ω, inner ℝ Q (observableCoarse H (squareRect N hN) ν hν θ 0 ω Q) ∂μ)
    (integrable_const _) (hPout.add hQout) (ae_of_all _ hθ)
  rw [integral_add hPout hQout] at hi
  simpa only [centreResponse, integral_const, IsProbabilityMeasure.measure_univ,
    Measure.real, ENNReal.toReal_one, one_smul] using hi

private theorem centreResponse_quadratic_nonneg (H : FaceObservable)
    (μ : Measure Environment) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ centreResponse μ H hN ν hν P P := by
  unfold centreResponse
  apply integral_nonneg
  intro θ
  apply integral_nonneg
  intro ω
  exact CelisoDuality.cellCoarse_quadratic_nonneg (squareRect N hN)
    (cellFaceData (squareRect N hN) θ 0 (fun y => H y ω)) ν hν P

private theorem centreResponse_zeroTrial_qq_le (H : FaceObservable)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ H hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  let U := squareRect N hN
  let f : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ (pair 0 q) (observableCoarse H U ν hν θ 0 ω (pair 0 q))
  have hnonneg (θ : GridOffset U) (ω : Environment) : 0 ≤ f θ ω :=
    CelisoDuality.cellCoarse_quadratic_nonneg U
      (cellFaceData U θ 0 (fun y => H y ω)) ν hν (pair 0 q)
  have hle (θ : GridOffset U) (ω : Environment) : f θ ω ≤ ν⁻¹ * ‖q‖ ^ 2 :=
    CelisoDuality.cellCoarse_zeroTrial_qq_le U
      (cellFaceData U θ 0 (fun y => H y ω)) ν hν q
  have hinner (θ : GridOffset U) : (∫ ω, f θ ω ∂μ) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
    have hi := integral_mono_of_nonneg
      (f := f θ) (g := fun _ : Environment => ν⁻¹ * ‖q‖ ^ 2)
      (ae_of_all _ (hnonneg θ)) (integrable_const (μ := μ) _)
      (ae_of_all _ (hle θ))
    simpa using hi
  change (∫ θ, ∫ ω, f θ ω ∂μ ∂offsetLaw U) ≤ ν⁻¹ * ‖q‖ ^ 2
  have hi := integral_mono_of_nonneg
    (f := fun θ => ∫ ω, f θ ω ∂μ) (g := fun _ : GridOffset U => ν⁻¹ * ‖q‖ ^ 2)
    (ae_of_all _ (fun θ => integral_nonneg (hnonneg θ)))
    (integrable_const (μ := offsetLaw U) _)
    (ae_of_all _ hinner)
  simpa using hi

/-- The full four-observable Young inequality, with every inner integrability
field discharged by local finite range. -/
theorem phaseOrbitMean_young {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      observableOrbitMean μ (phaseObservable B σ) hN ν hν P P +
        observableOrbitMean μ (phaseObservable B σ) hN ν hν Q Q := by
  have h0 := phaseObservable_locallyFiniteRange B σ
  have hR := reflectObservable_locallyFiniteRange h0
  have hT := transposeObservable_locallyFiniteRange h0
  have hQ := transposeObservable_locallyFiniteRange hR
  have y0 := centreResponse_young_of_locallyFiniteRange _ h0 μ hN ν hν P Q
  have yR := centreResponse_young_of_locallyFiniteRange _ hR μ hN ν hν P Q
  have yT := centreResponse_young_of_locallyFiniteRange _ hT μ hN ν hν P Q
  have yQ := centreResponse_young_of_locallyFiniteRange _ hQ μ hN ν hν P Q
  unfold observableOrbitMean
  linarith

/-- Nonnegativity survives the same four response representatives and both
expectations. -/
theorem phaseOrbitMean_quadratic_nonneg {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ observableOrbitMean μ (phaseObservable B σ) hN ν hν P P := by
  have h0 := centreResponse_quadratic_nonneg (phaseObservable B σ) μ hN ν hν P
  have hR := centreResponse_quadratic_nonneg
    (reflectObservable (phaseObservable B σ)) μ hN ν hν P
  have hT := centreResponse_quadratic_nonneg
    (transposeObservable (phaseObservable B σ)) μ hN ν hν P
  have hQ := centreResponse_quadratic_nonneg
    (transposeObservable (reflectObservable (phaseObservable B σ))) μ hN ν hν P
  unfold observableOrbitMean
  linarith

/-- The literal zero trial bounds the four-orbit pure-flux coefficient. -/
theorem phaseOrbitMean_zeroTrial_qq_le {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q : EuclideanSpace ℝ (Fin 2)) :
    observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  have h0 := centreResponse_zeroTrial_qq_le (phaseObservable B σ) μ hN ν hν q
  have hR := centreResponse_zeroTrial_qq_le
    (reflectObservable (phaseObservable B σ)) μ hN ν hν q
  have hT := centreResponse_zeroTrial_qq_le
    (transposeObservable (phaseObservable B σ)) μ hN ν hν q
  have hQ := centreResponse_zeroTrial_qq_le
    (transposeObservable (reflectObservable (phaseObservable B σ))) μ hN ν hν q
  unfold observableOrbitMean
  have hn : (0 : ℝ) ≤ ‖q‖ ^ 2 := sq_nonneg _
  have hνi : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
  have hc : 0 ≤ ν⁻¹ * ‖q‖ ^ 2 := mul_nonneg hνi hn
  linarith

/-- The scalar four-orbit product bound `ab ≥ 1`. -/
theorem one_le_phaseOrbitMean_pp00_mul_qq00 {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    1 ≤ observableOrbitMean μ (phaseObservable B σ) hN ν hν
        (pair CelisoTranspose.SquareOrbit.e0 0) (pair CelisoTranspose.SquareOrbit.e0 0) *
      observableOrbitMean μ (phaseObservable B σ) hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let P : Datum2 := pair CelisoTranspose.SquareOrbit.e0 0
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  let a := observableOrbitMean μ (phaseObservable B σ) hN ν hν P P
  let b := observableOrbitMean μ (phaseObservable B σ) hN ν hν Q Q
  have ha : 0 ≤ a := phaseOrbitMean_quadratic_nonneg B σ μ hN ν hν P
  have hb : 0 ≤ b := phaseOrbitMean_quadratic_nonneg B σ μ hN ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hy := phaseOrbitMean_young B σ μ hN ν hν P (t • Q)
    have hleft : 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) =
        2 * t := by
      change 2 * inner ℝ (pair CelisoTranspose.SquareOrbit.e0
        (0 : EuclideanSpace ℝ (Fin 2)))
        (exchange (EuclideanSpace ℝ (Fin 2))
          (t • pair 0 CelisoTranspose.SquareOrbit.e0)) = 2 * t
      rw [map_smul, real_inner_smul_right]
      simp
    have hscale : observableOrbitMean μ (phaseObservable B σ) hN ν hν
        (t • Q) (t • Q) = t ^ 2 * b := by
      have hlinear_left (R S : Datum2) :
          observableOrbitMean μ (phaseObservable B σ) hN ν hν (t • R) S =
            t * observableOrbitMean μ (phaseObservable B σ) hN ν hν R S := by
        unfold observableOrbitMean centreResponse
        simp_rw [real_inner_smul_left, integral_const_mul]
        ring
      have hlinear_right (R S : Datum2) :
          observableOrbitMean μ (phaseObservable B σ) hN ν hν R (t • S) =
            t * observableOrbitMean μ (phaseObservable B σ) hN ν hν R S := by
        unfold observableOrbitMean centreResponse
        simp_rw [map_smul, real_inner_smul_right, integral_const_mul]
        ring
      dsimp only [Q, b]
      rw [hlinear_left, hlinear_right]
      ring
    rw [hleft, hscale] at hy
    exact hy
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- Duality makes the four-orbit pure-flux coefficient strictly positive. -/
theorem phaseOrbitMean_qq00_pos {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 < observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  have hp := one_le_phaseOrbitMean_pp00_mul_qq00 B σ μ hN ν hν
  have hn := phaseOrbitMean_quadratic_nonneg B σ μ hN ν hν Q
  change 0 ≤ observableOrbitMean μ (phaseObservable B σ) hN ν hν Q Q at hn
  by_contra hnot
  have hz : observableOrbitMean μ (phaseObservable B σ) hN ν hν Q Q = 0 :=
    le_antisymm (not_lt.mp hnot) hn
  change 1 ≤ observableOrbitMean μ (phaseObservable B σ) hN ν hν
    (pair CelisoTranspose.SquareOrbit.e0 0) (pair CelisoTranspose.SquareOrbit.e0 0) *
      observableOrbitMean μ (phaseObservable B σ) hN ν hν Q Q at hp
  rw [hz, mul_zero] at hp
  linarith

/-- The zero-trial/duality normalization `ν ≤ b⁻¹`. -/
theorem nu_le_phaseOrbitMean_qq00_inv {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ν ≤ (observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0))⁻¹ := by
  have hbpos := phaseOrbitMean_qq00_pos B σ μ hN ν hν
  have hb := phaseOrbitMean_zeroTrial_qq_le B σ μ hN ν hν
    CelisoTranspose.SquareOrbit.e0
  have hb' : observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0) (pair 0 CelisoTranspose.SquareOrbit.e0) ≤ ν⁻¹ := by
    simpa using hb
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa using hi

/-- Oddness refers to the physical height reversal, not to an auxiliary sign
field or an independent mark. -/
private def ReversalOdd (H : FaceObservable) : Prop :=
  ∀ x ω, H x (SquareIce.reverse ω) = -H x ω

private lemma phaseObservable_reversalOdd {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase) :
    ReversalOdd (phaseObservable B σ) := by
  intro x ω
  exact B.phaseValue_reverse σ x ω

private lemma reflectObservable_reversalOdd {H : FaceObservable}
    (hH : ReversalOdd H) : ReversalOdd (reflectObservable H) := by
  intro x ω
  change H (reflectPoint x) (reflectEnvironment (SquareIce.reverse ω)) =
    -H (reflectPoint x) (reflectEnvironment ω)
  rw [reflect_reverse_commute, hH]

private lemma transposeObservable_reversalOdd {H : FaceObservable}
    (hH : ReversalOdd H) : ReversalOdd (transposeObservable H) := by
  intro x ω
  change -H (swapPoint x) (transposeEnvironment (SquareIce.reverse ω)) =
    -(-H (swapPoint x) (transposeEnvironment ω))
  rw [transpose_reverse_commute, hH]

private lemma cellFaceData_reverse {H : FaceObservable} (hH : ReversalOdd H)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    cellFaceData U θ x (fun y => H y (SquareIce.reverse ω)) =
      -cellFaceData U θ x (fun y => H y ω) := by
  funext f
  exact hH _ _

private lemma integral_observableCoarse_qp_reverse_eq_zero {H : FaceObservable}
    (hH : ReversalOdd H) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 q)
      (observableCoarse H U ν hν θ x ω (pair p 0)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  unfold observableCoarse
  rw [cellFaceData_reverse hH]
  exact FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp U
    (cellFaceData U θ x (fun y => H y ω)) ν hν q p

private lemma integral_observableCoarse_pq_reverse_eq_zero {H : FaceObservable}
    (hH : ReversalOdd H) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair p 0)
      (observableCoarse H U ν hν θ x ω (pair 0 q)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  unfold observableCoarse
  rw [cellFaceData_reverse hH]
  exact FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_pq U
    (cellFaceData U θ x (fun y => H y ω)) ν hν p q

private lemma centreResponse_qp_reverse_eq_zero_of_odd {H : FaceObservable}
    (hH : ReversalOdd H) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ H hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold centreResponse
  calc
    _ = ∫ _θ, (0 : ℝ) ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => integral_observableCoarse_qp_reverse_eq_zero
        hH hrev (squareRect N hN) ν hν θ 0 q p)
    _ = 0 := by simp

private lemma centreResponse_pq_reverse_eq_zero_of_odd {H : FaceObservable}
    (hH : ReversalOdd H) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ H hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold centreResponse
  calc
    _ = ∫ _θ, (0 : ℝ) ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => integral_observableCoarse_pq_reverse_eq_zero
        hH hrev (squareRect N hN) ν hν θ 0 p q)
    _ = 0 := by simp

/-- The potential-row/flux-column block vanishes after fourfold averaging. -/
theorem phaseOrbitMean_qp_reverse_eq_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 q) (pair p 0) = 0 := by
  have h0 := phaseObservable_reversalOdd B σ
  have hR := reflectObservable_reversalOdd h0
  have hT := transposeObservable_reversalOdd h0
  have hQ := transposeObservable_reversalOdd hR
  have z0 := centreResponse_qp_reverse_eq_zero_of_odd h0 hrev hN ν hν q p
  have zR := centreResponse_qp_reverse_eq_zero_of_odd hR hrev hN ν hν q p
  have zT := centreResponse_qp_reverse_eq_zero_of_odd hT hrev hN ν hν q p
  have zQ := centreResponse_qp_reverse_eq_zero_of_odd hQ hrev hN ν hν q p
  unfold observableOrbitMean
  rw [z0, zR, zT, zQ]
  ring

/-- The flux-row/potential-column block vanishes after fourfold averaging. -/
theorem phaseOrbitMean_pq_reverse_eq_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair p 0) (pair 0 q) = 0 := by
  have h0 := phaseObservable_reversalOdd B σ
  have hR := reflectObservable_reversalOdd h0
  have hT := transposeObservable_reversalOdd h0
  have hQ := transposeObservable_reversalOdd hR
  have z0 := centreResponse_pq_reverse_eq_zero_of_odd h0 hrev hN ν hν p q
  have zR := centreResponse_pq_reverse_eq_zero_of_odd hR hrev hN ν hν p q
  have zT := centreResponse_pq_reverse_eq_zero_of_odd hT hrev hN ν hν p q
  have zQ := centreResponse_pq_reverse_eq_zero_of_odd hQ hrev hN ν hν p q
  unfold observableOrbitMean
  rw [z0, zR, zT, zQ]
  ring

/-- The common four-orbit AE `celiso` package: scalar pp/qq blocks, both mixed
blocks zero, and the exact duality/zero-trial bounds. -/
theorem phaseOrbitMean_celiso_package {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ppObservableOrbitMatrix μ (phaseObservable B σ) hN ν hν =
        ppObservableOrbitMatrix μ (phaseObservable B σ) hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    qqObservableOrbitMatrix μ (phaseObservable B σ) hN ν hν =
        qqObservableOrbitMatrix μ (phaseObservable B σ) hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 e0) (pair e0 0) = 0 ∧
    observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair e0 0) (pair 0 e0) = 0 ∧
    1 ≤ observableOrbitMean μ (phaseObservable B σ) hN ν hν
        (pair e0 0) (pair e0 0) *
      observableOrbitMean μ (phaseObservable B σ) hN ν hν
        (pair 0 e0) (pair 0 e0) ∧
    0 < observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 e0) (pair 0 e0) ∧
    observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 e0) (pair 0 e0) ≤ ν⁻¹ ∧
    ν ≤ (observableOrbitMean μ (phaseObservable B σ) hN ν hν
      (pair 0 e0) (pair 0 e0))⁻¹ := by
  have hb := phaseOrbitMean_zeroTrial_qq_le B σ μ hN ν hν e0
  refine ⟨ppObservableOrbitMatrix_eq_scalar _ hreflect htrans hN ν hν,
    qqObservableOrbitMatrix_eq_scalar _ hreflect htrans hN ν hν,
    phaseOrbitMean_qp_reverse_eq_zero B σ hrev hN ν hν e0 e0,
    phaseOrbitMean_pq_reverse_eq_zero B σ hrev hN ν hν e0 e0,
    one_le_phaseOrbitMean_pp00_mul_qq00 B σ μ hN ν hν,
    phaseOrbitMean_qq00_pos B σ μ hN ν hν, ?_,
    nu_le_phaseOrbitMean_qq00_inv B σ μ hN ν hν⟩
  have hn : ‖(e0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    change ‖CelisoTranspose.SquareOrbit.e0‖ = 1
    exact CelisoDuality.norm_native_e0
  simpa [hn] using hb

end
end SquareIce.CelisoDuality.AEFourfoldMeanCell
