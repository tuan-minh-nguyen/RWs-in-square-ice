/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawCumulativePhysicalComparisonClient
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponse
import SquareIce.Components.AEMeanCellDuality
import SquareIce.Components.AEReflectionCell
import SquareIce.Components.AENormalizedMeanCellFixedBand

set_option maxHeartbeats 800000

/-!
# Raw/normalized cumulative mean-cell correction

This module compares the actual bounded-cell responses of the cumulative raw
and inverse-multiplicity-normalized fields.  It keeps the inverse-flux scale,
the duality defect and the multiplicity covariance surplus separate.  No
ordering of response matrices is inferred from scalar second moments.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments RawComponentConditionalMoments RawCumulativePhysicalComparison
open CompatibleO1 SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection.GridTranspose
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance rawMeanCellEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance rawMeanCellEdgeBorelSpace (U : Rect) :
    BorelSpace (Rect.EdgeField U) := ⟨rfl⟩

private def edgeEval (U : Rect) (e : Rect.Edge U) : Rect.EdgeField U →ₗ[ℝ] ℝ where
  toFun F := F e
  map_add' F H := rfl
  map_smul' c F := rfl

private lemma continuous_streamOperator_apply (U : Rect) :
    Continuous (fun z : (Rect.Face U → ℝ) × Rect.EdgeField U =>
      Rect.streamOperator U z.1 z.2) := by
  let b := stdOrthonormalBasis ℝ (Rect.EdgeField U)
  let v : (Rect.Face U → ℝ) × Rect.EdgeField U → Rect.EdgeField U :=
    fun z => Rect.streamOperator U z.1 z.2
  have heq : v = fun z => ∑ i, inner ℝ (b i) (v z) • b i := by
    funext z
    exact (b.sum_repr' (v z)).symm
  have hcoeff (i) : Continuous (fun z => inner ℝ (b i) (v z)) := by
    have he (e : Rect.Edge U) : Continuous (fun z : (Rect.Face U → ℝ) × Rect.EdgeField U =>
        z.2 e) := (edgeEval U e).continuous_of_finiteDimensional.comp continuous_snd
    have hf (f : Rect.Face U) : Continuous (fun z : (Rect.Face U → ℝ) × Rect.EdgeField U =>
        z.1 f) := (continuous_apply f).comp continuous_fst
    simp only [v, Rect.streamOperator_inner]
    unfold Rect.streamForm Rect.faceA Rect.faceB
    fun_prop (disch := aesop)
  change Continuous v
  rw [heq]
  exact continuous_finset_sum _ (fun i _hi => (hcoeff i).smul continuous_const)

/-- The literal cell restriction of one phase of a bounded augmented field. -/
def fixedPhaseCellFaceData (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice) : Rect.Face U → ℝ :=
  augmentedCellFaceData G U ((a.1, σ), a.2) x

private def fixedPhaseEmbed (σ : Phase) {U : Rect} (a : Environment × GridOffset U) :
    Ω × GridOffset U := ((a.1, σ), a.2)

private lemma measurable_fixedPhaseEmbed (σ : Phase) (U : Rect) :
    Measurable (fixedPhaseEmbed σ (U := U)) := by
  exact (measurable_fst.prodMk measurable_const).prodMk measurable_snd

private lemma measurable_fixedPhaseCellFaceData
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase) (U : Rect) (x : Lattice) :
    Measurable (fun a : Environment × GridOffset U => fixedPhaseCellFaceData G σ U a x) := by
  exact (measurable_augmentedCellFaceData_joint G U x).comp (measurable_fixedPhaseEmbed σ U)

private lemma measurable_fixedPhaseLocalGradient
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P) := by
  exact (measurable_augmentedLocalGradient G U ν hν P).comp (measurable_fixedPhaseEmbed σ U)

private lemma measurable_fixedPhaseLocalFlux
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      localFlux U ν hν (fixedPhaseCellFaceData G σ U a 0) P) := by
  exact (measurable_augmentedLocalFlux G U ν hν P).comp (measurable_fixedPhaseEmbed σ U)

private lemma measurable_fixedPhaseStreamGradient
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0)
        (localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P)) := by
  let b := stdOrthonormalBasis ℝ (Rect.EdgeField U)
  have hd := measurable_fixedPhaseCellFaceData G σ U 0
  have hg := measurable_fixedPhaseLocalGradient G σ U ν hν P
  have hd' (f : Rect.Face U) : Measurable (fun a : Environment × GridOffset U =>
      fixedPhaseCellFaceData G σ U a 0 f) := (measurable_pi_apply f).comp hd
  have hg' (e : Rect.Edge U) : Measurable (fun a : Environment × GridOffset U =>
      localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P e) :=
    (edgeEval U e).continuous_of_finiteDimensional.measurable.comp hg
  have hc (i) : Measurable (fun a : Environment × GridOffset U =>
      inner ℝ (b i) (Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0)
        (localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P))) := by
    simp only [Rect.streamOperator_inner]
    unfold Rect.streamForm Rect.faceA Rect.faceB
    fun_prop (disch := aesop)
  have heq : (fun a : Environment × GridOffset U =>
      Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0)
        (localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P)) =
      (fun a => ∑ i, inner ℝ (b i)
        (Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0)
          (localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P)) • b i) := by
    funext a
    exact (b.sum_repr' _).symm
  rw [heq]
  exact Finset.measurable_sum _ (fun i _hi => (hc i).smul_const (b i))

private lemma measurable_fixedPhaseCellCoarse_quadratic
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U => inner ℝ P
      (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν P)) := by
  have hg := measurable_fixedPhaseLocalGradient G σ U ν hν P
  have hj := measurable_fixedPhaseLocalFlux G σ U ν hν P
  have hk := measurable_fixedPhaseStreamGradient G σ U ν hν P
  have heq : (fun a : Environment × GridOffset U => inner ℝ P
      (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν P)) =
      (fun a => ν * ‖localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P‖ ^ 2 +
        ν⁻¹ * ‖localFlux U ν hν (fixedPhaseCellFaceData G σ U a 0) P -
          Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0)
            (localGradient U ν hν (fixedPhaseCellFaceData G σ U a 0) P)‖ ^ 2) := by
    funext a
    simpa only [CelisoDuality.cellCoarse, localPrimalMinimizer, localGradient, localFlux,
      streamEnergy] using (FiniteCell.coarseOperator_energy ν hν
        (Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) P)
  rw [heq]
  exact (hg.norm.pow_const 2).const_mul ν |>.add ((hj.sub hk).norm.pow_const 2 |>.const_mul ν⁻¹)

private def streamEval (U : Rect) (F : Rect.EdgeField U) :
    (Rect.Face U → ℝ) →ₗ[ℝ] Rect.EdgeField U where
  toFun g := Rect.streamOperator U g F
  map_add' g ψ := by
    apply ext_inner_left ℝ
    intro H
    rw [Rect.streamOperator_inner, inner_add_right,
      Rect.streamOperator_inner, Rect.streamOperator_inner]
    simp only [Rect.streamForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c g := by
    apply ext_inner_left ℝ
    intro H
    rw [Rect.streamOperator_inner, real_inner_smul_right, RingHom.id_apply,
      Rect.streamOperator_inner]
    unfold Rect.streamForm
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _he
    ring

private def cellConstantEnergyBound (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (P : Datum2) : ℝ :=
  let X := constantMap (datumConstant U) P
  let L := LinearMap.toContinuousLinearMap (streamEval U (WithLp.fst X))
  ν * ‖WithLp.fst X‖ ^ 2 + ν⁻¹ * (‖WithLp.snd X‖ + ‖L‖ * G.bound) ^ 2

private lemma norm_fixedPhaseCellFaceData_le (G : AugmentedBoundedCovariantFaceField)
    (σ : Phase) (U : Rect) (a : Environment × GridOffset U) (x : Lattice) :
    ‖fixedPhaseCellFaceData G σ U a x‖ ≤ G.bound := by
  have hb : 0 ≤ G.bound := (norm_nonneg (G.toFun (a.1, σ) 0)).trans (G.norm_le _ _)
  rw [pi_norm_le_iff_of_nonneg hb]
  intro f
  exact G.norm_le _ _

private lemma fixedPhaseCellCoarse_quadratic_mem_Icc
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    inner ℝ P (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν P) ∈
      Set.Icc 0 (cellConstantEnergyBound G U ν P) := by
  let X := constantMap (datumConstant U) P
  let L := LinearMap.toContinuousLinearMap (streamEval U (WithLp.fst X))
  have hnonneg := CelisoDuality.cellCoarse_quadratic_nonneg U
    (fixedPhaseCellFaceData G σ U a 0) ν hν P
  refine ⟨hnonneg, ?_⟩
  rw [FiniteCell.coarseOperator_energy]
  calc
    streamEnergy ν (Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0))
        (localPrimalMinimizer U ν hν (fixedPhaseCellFaceData G σ U a 0) P) ≤
      streamEnergy ν (Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0))
        (constantMap (datumConstant U) P + 0) := by
      apply primalMinimizer_energy_le
      exact (pairSubspace (Rect.potZero U) (Rect.solZero U)).zero_mem
    _ ≤ cellConstantEnergyBound G U ν P := by
      have hg := norm_fixedPhaseCellFaceData_le G σ U a 0
      have hb : 0 ≤ G.bound := (norm_nonneg (G.toFun (a.1, σ) 0)).trans (G.norm_le _ _)
      have hK : ‖Rect.streamOperator U (fixedPhaseCellFaceData G σ U a 0)
          (WithLp.fst X)‖ ≤ ‖L‖ * G.bound := by
        calc
          _ = ‖L (fixedPhaseCellFaceData G σ U a 0)‖ := rfl
          _ ≤ ‖L‖ * ‖fixedPhaseCellFaceData G σ U a 0‖ := L.le_opNorm _
          _ ≤ ‖L‖ * G.bound := mul_le_mul_of_nonneg_left hg (norm_nonneg L)
      simp only [cellConstantEnergyBound, X, L, add_zero, streamEnergy]
      have hn : ‖WithLp.snd X - Rect.streamOperator U
          (fixedPhaseCellFaceData G σ U a 0) (WithLp.fst X)‖ ≤
          ‖WithLp.snd X‖ + ‖L‖ * G.bound :=
        (norm_sub_le _ _).trans (add_le_add le_rfl hK)
      gcongr

private lemma integrable_fixedPhaseCellCoarse_quadratic
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (U : Rect) {μ : Measure Environment} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (fun a : Environment × GridOffset U => inner ℝ P
      (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν P))
      (μ.prod (offsetLaw U)) := by
  letI : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  apply Integrable.of_bound
    (measurable_fixedPhaseCellCoarse_quadratic G σ U ν hν P).aestronglyMeasurable
    (cellConstantEnergyBound G U ν P)
  filter_upwards with a
  have ha := fixedPhaseCellCoarse_quadratic_mem_Icc G σ U ν hν P a
  rw [Real.norm_eq_abs, abs_of_nonneg ha.1]
  exact ha.2

/-- The face observable of a bounded augmented field restricted to one phase. -/
def fixedPhaseObservable (G : AugmentedBoundedCovariantFaceField) (σ : Phase) :
    SquareIce.CelisoReflection.AEObservableResponse.FaceObservable := fun x ω => G.toFun (ω, σ) x

/-- `centreResponse` of a bounded phase section is a joint coarse-response
integral on environment and offset, with no finite-range map imposed. -/
theorem centreResponse_fixedPhase_eq_joint
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsFiniteMeasure μ] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν P P =
      ∫ a : Environment × GridOffset (squareRect N hN), inner ℝ P
        (CelisoDuality.cellCoarse (squareRect N hN)
          (fixedPhaseCellFaceData G σ (squareRect N hN) a 0) ν hν P)
        ∂μ.prod (offsetLaw (squareRect N hN)) := by
  letI : IsProbabilityMeasure (offsetLaw (squareRect N hN)) := by
    unfold offsetLaw
    infer_instance
  let f : Environment × GridOffset (squareRect N hN) → ℝ := fun a => inner ℝ P
    (CelisoDuality.cellCoarse (squareRect N hN)
      (fixedPhaseCellFaceData G σ (squareRect N hN) a 0) ν hν P)
  have hi : Integrable f (μ.prod (offsetLaw (squareRect N hN))) := by
    simpa only [f] using (integrable_fixedPhaseCellCoarse_quadratic
      G σ (squareRect N hN) (μ := μ) ν hν P)
  exact (integral_prod_symm f hi).symm

/-- Nonnegativity of every bounded-cell quadratic on a fixed phase. -/
theorem centreResponse_fixedPhase_quadratic_nonneg
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    (μ : Measure Environment) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν P P := by
  unfold SquareIce.CelisoReflection.AEObservableResponse.centreResponse
  apply integral_nonneg
  intro θ
  apply integral_nonneg
  intro ω
  exact CelisoDuality.cellCoarse_quadratic_nonneg _ _ _ _ P

/-- The literal zero trial on the bounded fixed-phase cell. -/
theorem centreResponse_fixedPhase_zeroTrial_qq_le
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair 0 q) (FiniteCell.pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  letI : IsProbabilityMeasure (offsetLaw (squareRect N hN)) := by
    unfold offsetLaw
    infer_instance
  let U := squareRect N hN
  let f : Environment × GridOffset U → ℝ := fun a => inner ℝ (FiniteCell.pair 0 q)
    (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν (FiniteCell.pair 0 q))
  have hf : Integrable f (μ.prod (offsetLaw U)) :=
    integrable_fixedPhaseCellCoarse_quadratic G σ U ν hν _
  have hle : (∫ a, f a ∂μ.prod (offsetLaw U)) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
    have hi := integral_mono_of_nonneg
      (f := f) (g := fun _ : Environment × GridOffset U => ν⁻¹ * ‖q‖ ^ 2)
      (ae_of_all _ (fun a => CelisoDuality.cellCoarse_quadratic_nonneg U
        (fixedPhaseCellFaceData G σ U a 0) ν hν (FiniteCell.pair 0 q)))
      (integrable_const (μ := μ.prod (offsetLaw U)) _)
      (ae_of_all _ (fun a => CelisoDuality.cellCoarse_zeroTrial_qq_le U
        (fixedPhaseCellFaceData G σ U a 0) ν hν q))
    simpa only [integral_const, IsProbabilityMeasure.measure_univ, Measure.real,
      ENNReal.toReal_one, one_smul] using hi
  rw [centreResponse_fixedPhase_eq_joint G σ hN ν hν]
  exact hle

/-- Unconditional mean Young inequality on every bounded phase section. -/
theorem centreResponse_fixedPhase_young
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (FiniteCell.exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν P P +
      SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν Q Q := by
  let U := squareRect N hN
  letI : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  let f : Environment × GridOffset U → Datum2 → ℝ := fun a R => inner ℝ R
    (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν R)
  have hP : Integrable (fun a => f a P) (μ.prod (offsetLaw U)) :=
    integrable_fixedPhaseCellCoarse_quadratic G σ U ν hν P
  have hQ : Integrable (fun a => f a Q) (μ.prod (offsetLaw U)) :=
    integrable_fixedPhaseCellCoarse_quadratic G σ U ν hν Q
  have hy := CelisoDuality.integral_cellCoarse_young U
    (fun a => fixedPhaseCellFaceData G σ U a 0) ν hν P Q hP hQ
  rw [centreResponse_fixedPhase_eq_joint G σ hN ν hν P,
    centreResponse_fixedPhase_eq_joint G σ hN ν hν Q]
  exact hy

/-- The aligned potential/flux product is at least one for every bounded
fixed-phase cell. -/
theorem one_le_centreResponse_fixedPhase_pp00_mul_qq00
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 0)
      (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 0) *
    SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0)
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let P : Datum2 := FiniteCell.pair CelisoTranspose.SquareOrbit.e0 0
  let Q : Datum2 := FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0
  let a := SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν P P
  let b := SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν Q Q
  have ha : 0 ≤ a := centreResponse_fixedPhase_quadratic_nonneg G σ μ hN ν hν P
  have hb : 0 ≤ b := centreResponse_fixedPhase_quadratic_nonneg G σ μ hN ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hy := centreResponse_fixedPhase_young G σ (μ := μ) hN ν hν P (t • Q)
    have hleft : 2 * inner ℝ P (FiniteCell.exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) = 2 * t := by
      change 2 * inner ℝ (FiniteCell.pair CelisoTranspose.SquareOrbit.e0
        (0 : EuclideanSpace ℝ (Fin 2)))
        (FiniteCell.exchange (EuclideanSpace ℝ (Fin 2))
          (t • FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0)) = 2 * t
      rw [map_smul, real_inner_smul_right]
      simp
    have hscale : SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
        hN ν hν (t • Q) (t • Q) = t ^ 2 * b := by
      have hlinear_left (R S : Datum2) :
          SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
            hN ν hν (t • R) S = t *
          SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
            hN ν hν R S := by
        unfold SquareIce.CelisoReflection.AEObservableResponse.centreResponse
        simp_rw [real_inner_smul_left, integral_const_mul]
      have hlinear_right (R S : Datum2) :
          SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
            hN ν hν R (t • S) = t *
          SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
            hN ν hν R S := by
        unfold SquareIce.CelisoReflection.AEObservableResponse.centreResponse
        simp_rw [map_smul, real_inner_smul_right, integral_const_mul]
      dsimp only [Q, b]
      rw [hlinear_left, hlinear_right]
      ring
    rw [hleft, hscale] at hy
    exact hy
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- Strict positivity of the pure-flux response follows from duality, not from
nonvanishing of the random field. -/
theorem centreResponse_fixedPhase_qq00_pos
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    0 < SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0)
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let Q : Datum2 := FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0
  have hp := one_le_centreResponse_fixedPhase_pp00_mul_qq00 G σ (μ := μ) hN ν hν
  have hn := centreResponse_fixedPhase_quadratic_nonneg G σ μ hN ν hν Q
  change 0 ≤ SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
    hN ν hν Q Q at hn
  by_contra hnot
  have hz : SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
      hN ν hν Q Q = 0 := le_antisymm (not_lt.mp hnot) hn
  change 1 ≤ SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
      hN ν hν (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 0)
      (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 0) *
    SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
      hN ν hν Q Q at hp
  rw [hz, mul_zero] at hp
  linarith

/-- The bounded-cell inverse-flux scale is at least the mass. -/
theorem nu_le_centreResponse_fixedPhase_qq00_inv
    (G : AugmentedBoundedCovariantFaceField) (σ : Phase)
    {μ : Measure Environment} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ν ≤ (SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0)
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0))⁻¹ := by
  have hbpos := centreResponse_fixedPhase_qq00_pos G σ (μ := μ) hN ν hν
  have hb := centreResponse_fixedPhase_zeroTrial_qq_le G σ (μ := μ) hN ν hν
    CelisoTranspose.SquareOrbit.e0
  have hb' : SquareIce.CelisoReflection.AEObservableResponse.centreResponse μ (fixedPhaseObservable G σ)
      hN ν hν (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0)
      (FiniteCell.pair 0 CelisoTranspose.SquareOrbit.e0) ≤ ν⁻¹ := by
    simpa using hb
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa using hi


/-- The raw cumulative field on the actual phase-augmented carrier. -/
noncomputable def cumulativeRawAugmentedFaceField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : AugmentedBoundedCovariantFaceField :=
  toAugmentedBoundedCovariantFaceField (RawCumulativePhysicalComparison.cumulativeRawPhaseField D hfinite N)

/-- Raw and normalized cumulative observables on the same fixed phase. -/
def cumulativeRawPhaseObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) : SquareIce.CelisoReflection.AEObservableResponse.FaceObservable :=
  fixedPhaseObservable (cumulativeRawAugmentedFaceField D hfinite N) σ

/-- The canonical one-copy observable, using the pre-existing augmented field. -/
def cumulativeNormalizedPhaseObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) : SquareIce.CelisoReflection.AEObservableResponse.FaceObservable :=
  fixedPhaseObservable (cumulativeAugmentedFaceField D hfinite N) σ

/-- Actual raw cumulative mean-cell matrix in the existing native datum basis. -/
noncomputable def cumulativeRawMeanCellMatrix (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => SquareIce.CelisoReflection.AEObservableResponse.centreResponse D.π
    (cumulativeRawPhaseObservable D hfinite Ncut σ) hNcell ν hν
    (nativeMeanCellBasis i) (nativeMeanCellBasis j)

/-- Actual normalized cumulative mean-cell matrix with identical cell,
phase, mass and datum conventions. -/
noncomputable def cumulativeNormalizedMeanCellMatrix (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => SquareIce.CelisoReflection.AEObservableResponse.centreResponse D.π
    (cumulativeNormalizedPhaseObservable D hfinite Ncut σ) hNcell ν hν
    (nativeMeanCellBasis i) (nativeMeanCellBasis j)

/-- Selected scalar coefficients of a mean-cell matrix. -/
def meanCellPP00 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  M (Sum.inl 0) (Sum.inl 0)

/-- The pure-flux coefficient used by the local inverse-flux scale. -/
def meanCellQQ00 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  M (Sum.inr 0) (Sum.inr 0)

/-- The scalar pressure product retained in the finite-cutoff correction. -/
def meanCellPressure (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  meanCellPP00 M * meanCellQQ00 M

/-- Local inverse-flux scale; it is not identified with a global `s`. -/
def meanCellInverseFlux (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  (meanCellQQ00 M)⁻¹

/-- Local determinant defect; it is not identified with a global `d`. -/
def meanCellDefect (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  2 * (meanCellPressure M - 1)

theorem meanCellDefect_nonneg_of_one_le_pressure
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    (hM : 1 ≤ meanCellPressure M) : 0 ≤ meanCellDefect M := by
  unfold meanCellDefect
  linarith

theorem meanCellInverseFlux_sub (M K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hM : meanCellQQ00 M ≠ 0) (hK : meanCellQQ00 K ≠ 0) :
    meanCellInverseFlux M - meanCellInverseFlux K =
      (meanCellQQ00 K - meanCellQQ00 M) / (meanCellQQ00 M * meanCellQQ00 K) := by
  unfold meanCellInverseFlux
  field_simp

/-- The exact potential coefficient represented by inverse flux and defect. -/
theorem meanCellPP00_eq_inverseFlux_mul_one_add_defect_half
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hM : meanCellQQ00 M ≠ 0) :
    meanCellPP00 M = meanCellInverseFlux M * (1 + meanCellDefect M / 2) := by
  unfold meanCellPP00 meanCellInverseFlux meanCellDefect meanCellPressure meanCellQQ00 at *
  field_simp
  simp only [meanCellPP00]
  ring

/-- Exact potential correction, retaining the defect-weighted surplus. -/
theorem meanCellPP00_sub_eq_inverseFlux_add_defect_correction
    (M K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hM : meanCellQQ00 M ≠ 0) (hK : meanCellQQ00 K ≠ 0) :
    meanCellPP00 M - meanCellPP00 K =
      (meanCellInverseFlux M - meanCellInverseFlux K) +
      (meanCellInverseFlux M * meanCellDefect M -
        meanCellInverseFlux K * meanCellDefect K) / 2 := by
  rw [meanCellPP00_eq_inverseFlux_mul_one_add_defect_half M hM,
    meanCellPP00_eq_inverseFlux_mul_one_add_defect_half K hK]
  ring

/-- The exact pressure correction is one half of the defect difference. -/
theorem meanCellPressure_sub_eq_defect_sub_div_two
    (M K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    meanCellPressure M - meanCellPressure K =
      (meanCellDefect M - meanCellDefect K) / 2 := by
  unfold meanCellDefect meanCellPressure
  ring

private lemma cumulativeRaw_product_bound (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ meanCellPressure (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  simpa only [meanCellPressure, meanCellPP00, meanCellQQ00,
    cumulativeRawMeanCellMatrix, cumulativeRawPhaseObservable, nativeMeanCellBasis,
    Matrix.cons_val_zero] using
    (one_le_centreResponse_fixedPhase_pp00_mul_qq00
      (cumulativeRawAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν)

private lemma cumulativeNormalized_product_bound (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ meanCellPressure (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  simpa only [meanCellPressure, meanCellPP00, meanCellQQ00,
    cumulativeNormalizedMeanCellMatrix, cumulativeNormalizedPhaseObservable,
    nativeMeanCellBasis, Matrix.cons_val_zero] using
    (one_le_centreResponse_fixedPhase_pp00_mul_qq00
      (cumulativeAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν)

/-- The raw cumulative local defect is nonnegative at every finite cutoff. -/
theorem cumulativeRawMeanCellDefect_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 ≤ meanCellDefect (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) :=
  meanCellDefect_nonneg_of_one_le_pressure
    (cumulativeRaw_product_bound D hfinite Ncut σ hNcell ν hν)

/-- The normalized cumulative local defect is nonnegative at every cutoff. -/
theorem cumulativeNormalizedMeanCellDefect_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 ≤ meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) :=
  meanCellDefect_nonneg_of_one_le_pressure
    (cumulativeNormalized_product_bound D hfinite Ncut σ hNcell ν hν)

/-- Strict raw pure-flux positivity on the actual finite-cutoff cell. -/
theorem cumulativeRawMeanCellMatrix_qq00_pos (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 < meanCellQQ00 (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  simpa only [meanCellQQ00, cumulativeRawMeanCellMatrix, cumulativeRawPhaseObservable,
    nativeMeanCellBasis, Matrix.cons_val_zero] using
    (centreResponse_fixedPhase_qq00_pos
      (cumulativeRawAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν)

/-- Strict normalized pure-flux positivity on the same cell. -/
theorem cumulativeNormalizedMeanCellMatrix_qq00_pos (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 < meanCellQQ00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  simpa only [meanCellQQ00, cumulativeNormalizedMeanCellMatrix,
    cumulativeNormalizedPhaseObservable, nativeMeanCellBasis, Matrix.cons_val_zero] using
    (centreResponse_fixedPhase_qq00_pos
      (cumulativeAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν)

/-- Exact raw-minus-normalized pressure correction at finite cutoff. -/
theorem cumulativeMeanCellPressure_correction (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    meanCellPressure (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellPressure (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) =
    (meanCellDefect (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) / 2 :=
  meanCellPressure_sub_eq_defect_sub_div_two _ _

/-- Exact raw-minus-normalized inverse-flux formula, with both cell response
coefficients retained; no ratio is assigned to the covariance surplus. -/
theorem cumulativeMeanCellInverseFlux_correction (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    meanCellInverseFlux (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellInverseFlux (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) =
    (meanCellQQ00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellQQ00 (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) /
    (meanCellQQ00 (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) *
      meanCellQQ00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) := by
  apply meanCellInverseFlux_sub
  · exact ne_of_gt (cumulativeRawMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν)
  · exact ne_of_gt (cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν)

/-- Exact potential correction, isolating inverse-flux variation and the
remaining defect-weighted surplus. -/
theorem cumulativeMeanCellPotential_correction (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    meanCellPP00 (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellPP00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) =
    (meanCellInverseFlux (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellInverseFlux (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) +
    (meanCellInverseFlux (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) *
      meanCellDefect (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellInverseFlux (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) *
      meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) / 2 := by
  apply meanCellPP00_sub_eq_inverseFlux_add_defect_correction
  · exact ne_of_gt (cumulativeRawMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν)
  · exact ne_of_gt (cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν)

/-- The explicit diagonal covariance surplus at one phase and face. -/
def cumulativeMultiplicityCovarianceSurplus (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ∫ ω, physicalMultiplicityMomentExcess D hfinite m
    (x - phaseAnchor σ) (x - phaseAnchor σ) ω ∂D.π

/-- The scalar second-moment error is exactly the declared surplus. -/
theorem cumulativeMoment_error_eq_covarianceSurplus
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (∫ ω, cumulativeRawPhaseValue D hfinite N σ x ω *
        cumulativeRawPhaseValue D hfinite N σ x ω ∂D.π) -
      (∫ ω, cumulativeNormalizedPhaseValue D hfinite N σ x ω *
        cumulativeNormalizedPhaseValue D hfinite N σ x ω ∂D.π) =
      cumulativeMultiplicityCovarianceSurplus D hfinite N σ x :=
  RawCumulativePhysicalComparison.integral_cumulativeRawMoment_sub_integral_cumulativeNormalizedMoment
    S hfinite N σ x x

/-- E3 makes the diagonal covariance surplus nonnegative. -/
theorem cumulativeMultiplicityCovarianceSurplus_nonneg
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    0 ≤ cumulativeMultiplicityCovarianceSurplus D hfinite N σ x := by
  rw [← cumulativeMoment_error_eq_covarianceSurplus S hfinite N σ x]
  have h := RawCumulativePhysicalComparison.integral_cumulativeNormalizedSecondMoment_le_raw
    S hfinite N σ x
  simp only [pow_two] at h
  exact sub_nonneg.mpr h

/-- A concrete two-by-two, unit-mass nonzero response client.  Positivity is
coercivity of the actual cell problem; it does not depend on a nonzero field. -/
theorem cumulative_twoByTwo_nonzero_response_client (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) :
    let hNcell : 0 < 2 := by norm_num
    let hν : 0 < (1 : ℝ) := by norm_num
    0 < meanCellQQ00 (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell 1 hν) ∧
    0 < meanCellQQ00 (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell 1 hν) ∧
    0 ≤ meanCellDefect (cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell 1 hν) ∧
    0 ≤ meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell 1 hν) := by
  dsimp only
  exact ⟨cumulativeRawMeanCellMatrix_qq00_pos D hfinite Ncut σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite Ncut σ (by norm_num) 1 (by norm_num),
    cumulativeRawMeanCellDefect_nonneg D hfinite Ncut σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellDefect_nonneg D hfinite Ncut σ (by norm_num) 1 (by norm_num)⟩

/-- Arithmetic obstruction to replacing mean-cell matrices using only a
nonnegative covariance surplus and nonnegative duality defects.  This is a
scalar counterexample to that proposed inference, not an environment-law computation. -/
theorem covarianceSurplus_defects_do_not_force_pp_order :
    ¬ ∀ (surplus : ℝ) (Mraw Mnorm : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      0 ≤ surplus → 0 ≤ meanCellDefect Mraw → 0 ≤ meanCellDefect Mnorm →
      meanCellPP00 Mnorm ≤ meanCellPP00 Mraw := by
  classical
  intro h
  let M (a : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.diagonal (fun k => if k = Sum.inl 0 then a else 1)
  have hd (a : ℝ) (ha : 1 ≤ a) : 0 ≤ meanCellDefect (M a) := by
    simp [M, meanCellDefect, meanCellPressure, meanCellPP00, meanCellQQ00]
    nlinarith
  have hle := h 1 (M 1) (M 2) (by norm_num) (hd 1 le_rfl) (hd 2 (by norm_num))
  norm_num [M, meanCellPP00] at hle

end

end SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
