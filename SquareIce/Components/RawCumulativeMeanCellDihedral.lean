/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawCumulativeMeanCellCorrection
import SquareIce.Components.AEFourfoldMeanCellAssembly

set_option maxHeartbeats 800000

/-!
# Reversal and dihedral blocks of cumulative bounded-cell responses

The raw and one-copy cumulative fields are odd under the actual height
reversal.  Consequently their fixed-phase weighted-cell responses have zero
mixed potential/flux blocks at every finite dyadic cutoff.  After the genuine
four-observable spatial average, reflection and transposition also make the
potential and flux blocks scalar.  The cutoff, square-cell size and mass are
unchanged throughout.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments RawComponentConditionalMoments
open RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open CompatibleO1 SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection GridTranspose
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoTranspose.DihedralObservable
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

local instance cumulativeDihedralOffsetProbability1 (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Reversal preserves the marked multiplicity of every actual component. -/
theorem componentMultiplicity_reverse (i : OddFaceIndex) (ω : Environment) :
    componentMultiplicity (normalizedHeight (SquareIce.reverse ω)) i.1 =
      componentMultiplicity (normalizedHeight ω) i.1 := by
  unfold componentMultiplicity
  rw [CelisoSymmetry.complementComponent_reverse]

/-- One inverse-multiplicity physical summand is odd under height reversal. -/
theorem normalizedSummand_reverse (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) :
    normalizedSummand i x (SquareIce.reverse ω) = -normalizedSummand i x ω := by
  unfold normalizedSummand AEActualBandData.saturatedSummand
  rw [componentMultiplicity_reverse, componentPotentialOrZero_reverse,
    CelisoSymmetry.oddSpin_reverse ω i.2]
  push_cast
  ring

/-- Multiplicity normalization preserves exact band oddness. -/
theorem normalizedValue_reverse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (ω : Environment) :
    ComponentNormalized.AEActualBandData.normalizedValue B x (SquareIce.reverse ω) =
      -ComponentNormalized.AEActualBandData.normalizedValue B x ω := by
  unfold ComponentNormalized.AEActualBandData.normalizedValue
  rw [B.components_reverse, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  exact normalizedSummand_reverse ⟨B.seed i, B.oddSeed i⟩ x ω

/-- The one-copy band is reversal odd on either checkerboard phase. -/
theorem normalizedPhaseValue_reverse {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase) (x : Lattice)
    (ω : Environment) :
    normalizedPhaseValue B σ x (SquareIce.reverse ω) =
      -normalizedPhaseValue B σ x ω := by
  unfold normalizedPhaseValue
  rw [show translate (phaseAnchor σ) (SquareIce.reverse ω) =
    SquareIce.reverse (translate (phaseAnchor σ) ω) from rfl, normalizedValue_reverse]

/-- The literal raw cumulative field is reversal odd at every cutoff. -/
theorem cumulativeRawPhaseValue_reverse (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) :
    cumulativeRawPhaseValue D hfinite N σ x (SquareIce.reverse ω) =
      -cumulativeRawPhaseValue D hfinite N σ x ω := by
  unfold cumulativeRawPhaseValue
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  exact (AEActualBandData.dyadicBand D hfinite n).phaseValue_reverse σ x ω

/-- The actual one-copy cumulative field is reversal odd at the same cutoff. -/
theorem cumulativeNormalizedPhaseValue_reverse (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) :
    cumulativeNormalizedPhaseValue D hfinite N σ x (SquareIce.reverse ω) =
      -cumulativeNormalizedPhaseValue D hfinite N σ x ω := by
  unfold cumulativeNormalizedPhaseValue
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  exact normalizedPhaseValue_reverse (AEActualBandData.dyadicBand D hfinite n) σ x ω

/-- Raw cumulative face observable oddness, in the actual bounded-field
representation used by the mean-cell correction. -/
theorem cumulativeRawPhaseObservable_reverse (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) :
    cumulativeRawPhaseObservable D hfinite N σ x (SquareIce.reverse ω) =
      -cumulativeRawPhaseObservable D hfinite N σ x ω := by
  exact cumulativeRawPhaseValue_reverse D hfinite N σ x ω

/-- One-copy cumulative face observable oddness on the identical carrier. -/
theorem cumulativeNormalizedPhaseObservable_reverse (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) :
    cumulativeNormalizedPhaseObservable D hfinite N σ x (SquareIce.reverse ω) =
      -cumulativeNormalizedPhaseObservable D hfinite N σ x ω := by
  exact cumulativeNormalizedPhaseValue_reverse D hfinite N σ x ω

/-- Public observable-level reversal cancellation.  No finite-range map,
integrability premise or phase-band structure is needed. -/
theorem centreResponse_qp_reverse_eq_zero_of_odd {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 q)
      (observableCoarse H U ν hν θ x ω (pair p 0)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  unfold observableCoarse
  have hdata : cellFaceData U θ x (fun y => H y (SquareIce.reverse ω)) =
      -cellFaceData U θ x (fun y => H y ω) := by
    funext f
    exact hodd _ _
  rw [hdata]
  exact FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp U
    (cellFaceData U θ x (fun y => H y ω)) ν hν q p

/-- The opposite mixed block under the same physical reversal Hypothesis. -/
theorem centreResponse_pq_reverse_eq_zero_of_odd {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair p 0)
      (observableCoarse H U ν hν θ x ω (pair 0 q)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  unfold observableCoarse
  have hdata : cellFaceData U θ x (fun y => H y (SquareIce.reverse ω)) =
      -cellFaceData U θ x (fun y => H y ω) := by
    funext f
    exact hodd _ _
  rw [hdata]
  exact FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_pq U
    (cellFaceData U θ x (fun y => H y ω)) ν hν p q

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection GridTranspose
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoTranspose.DihedralObservable
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

local instance cumulativeDihedralOffsetProbability2 (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Offset-averaged `qp` cancellation for an arbitrary reversal-odd observable. -/
theorem centreResponse_qp_reverse_eq_zero_of_odd_averaged {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ H hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold centreResponse
  calc
    _ = ∫ _θ, (0 : ℝ) ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => centreResponse_qp_reverse_eq_zero_of_odd
        hodd hrev (squareRect N hN) ν hν θ 0 q p)
    _ = 0 := by simp

/-- Offset-averaged `pq` cancellation for the same observable and cell. -/
theorem centreResponse_pq_reverse_eq_zero_of_odd_averaged {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ H hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold centreResponse
  calc
    _ = ∫ _θ, (0 : ℝ) ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => centreResponse_pq_reverse_eq_zero_of_odd
        hodd hrev (squareRect N hN) ν hν θ 0 p q)
    _ = 0 := by simp

/-- Every raw cumulative potential-row/flux-column entry vanishes at fixed
cutoff; no spatial-orbit average is needed for the mixed blocks. -/
theorem cumulativeRawMeanCellMatrix_pq_reverse_eq_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν
      (Sum.inl i) (Sum.inr j) = 0 := by
  exact centreResponse_pq_reverse_eq_zero_of_odd_averaged
    (cumulativeRawPhaseObservable_reverse D hfinite Ncut σ) hrev hNcell ν hν _ _

/-- Every one-copy cumulative potential-row/flux-column entry vanishes on the
same law, cutoff, square and mass. -/
theorem cumulativeNormalizedMeanCellMatrix_pq_reverse_eq_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
      (Sum.inl i) (Sum.inr j) = 0 := by
  exact centreResponse_pq_reverse_eq_zero_of_odd_averaged
    (cumulativeNormalizedPhaseObservable_reverse D hfinite Ncut σ) hrev hNcell ν hν _ _

/-- The raw flux-row/potential-column block vanishes as well. -/
theorem cumulativeRawMeanCellMatrix_qp_reverse_eq_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν
      (Sum.inr i) (Sum.inl j) = 0 := by
  exact centreResponse_qp_reverse_eq_zero_of_odd_averaged
    (cumulativeRawPhaseObservable_reverse D hfinite Ncut σ) hrev hNcell ν hν _ _

/-- The one-copy flux-row/potential-column block vanishes as well. -/
theorem cumulativeNormalizedMeanCellMatrix_qp_reverse_eq_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
      (Sum.inr i) (Sum.inl j) = 0 := by
  exact centreResponse_qp_reverse_eq_zero_of_odd_averaged
    (cumulativeNormalizedPhaseObservable_reverse D hfinite Ncut σ) hrev hNcell ν hν _ _

/-- Native reflection commutes with the physical height reversal. -/
theorem reflectEnvironment_reverse_commute (ω : Environment) :
    reflectEnvironment (SquareIce.reverse ω) =
      SquareIce.reverse (reflectEnvironment ω) := by
  apply Environment.ext <;> funext x <;>
    simp [reflectEnvironment, SquareIce.reverse, reflectPoint]

/-- Native transposition commutes with the physical height reversal. -/
theorem transposeEnvironment_reverse_commute (ω : Environment) :
    transposeEnvironment (SquareIce.reverse ω) =
      SquareIce.reverse (transposeEnvironment ω) := by
  apply Environment.ext <;> funext x <;>
    simp [transposeEnvironment, SquareIce.reverse]

/-- Reflection preserves reversal oddness of an observable. -/
theorem reflectObservable_reverse_odd {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω) :
    ∀ x ω, reflectObservable H x (SquareIce.reverse ω) = -reflectObservable H x ω := by
  intro x ω
  change H (reflectPoint x) (reflectEnvironment (SquareIce.reverse ω)) =
    -H (reflectPoint x) (reflectEnvironment ω)
  rw [reflectEnvironment_reverse_commute, hodd]

/-- Oriented transposition preserves reversal oddness. -/
theorem transposeObservable_reverse_odd {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω) :
    ∀ x ω, transposeObservable H x (SquareIce.reverse ω) = -transposeObservable H x ω := by
  intro x ω
  change -H (swapPoint x) (transposeEnvironment (SquareIce.reverse ω)) =
    -(-H (swapPoint x) (transposeEnvironment ω))
  rw [transposeEnvironment_reverse_commute, hodd]

/-- The four-observable `qp` response vanishes for any reversal-odd input. -/
theorem observableOrbitMean_qp_reverse_eq_zero_of_odd {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    observableOrbitMean μ H hN ν hν (pair 0 q) (pair p 0) = 0 := by
  have hR := reflectObservable_reverse_odd hodd
  have hT := transposeObservable_reverse_odd hodd
  have hQ := transposeObservable_reverse_odd hR
  unfold observableOrbitMean
  rw [centreResponse_qp_reverse_eq_zero_of_odd_averaged hodd hrev hN ν hν,
    centreResponse_qp_reverse_eq_zero_of_odd_averaged hR hrev hN ν hν,
    centreResponse_qp_reverse_eq_zero_of_odd_averaged hT hrev hN ν hν,
    centreResponse_qp_reverse_eq_zero_of_odd_averaged hQ hrev hN ν hν]
  ring

/-- The four-observable `pq` response vanishes for any reversal-odd input. -/
theorem observableOrbitMean_pq_reverse_eq_zero_of_odd {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    observableOrbitMean μ H hN ν hν (pair p 0) (pair 0 q) = 0 := by
  have hR := reflectObservable_reverse_odd hodd
  have hT := transposeObservable_reverse_odd hodd
  have hQ := transposeObservable_reverse_odd hR
  unfold observableOrbitMean
  rw [centreResponse_pq_reverse_eq_zero_of_odd_averaged hodd hrev hN ν hν,
    centreResponse_pq_reverse_eq_zero_of_odd_averaged hR hrev hN ν hν,
    centreResponse_pq_reverse_eq_zero_of_odd_averaged hT hrev hN ν hν,
    centreResponse_pq_reverse_eq_zero_of_odd_averaged hQ hrev hN ν hν]
  ring

/-- Full mean-cell matrix of the actual four-observable response average. -/
noncomputable def observableOrbitMeanCellMatrix (μ : Measure Environment)
    (H : FaceObservable) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => observableOrbitMean μ H hN ν hν
    (nativeMeanCellBasis i) (nativeMeanCellBasis j)

/-- A scalar `pp` block, scalar `qq` block and two zero mixed blocks in the
native potential/flux sum basis. -/
def scalarMeanCellFourBlock (a b : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
    (b • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Exact four-block scalarity for every observable satisfying the actual
reversal-oddness identity.  Only the fourfold average is asserted scalar. -/
theorem observableOrbitMeanCellMatrix_eq_scalarFourBlock {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMeanCellMatrix μ H hN ν hν =
      scalarMeanCellFourBlock
        (observableOrbitMeanCellMatrix μ H hN ν hν (Sum.inl 0) (Sum.inl 0))
        (observableOrbitMeanCellMatrix μ H hN ν hν (Sum.inr 0) (Sum.inr 0)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · have h := congrFun (congrFun
      (ppObservableOrbitMatrix_eq_scalar H hreflect htrans hN ν hν) i) j
    simpa [observableOrbitMeanCellMatrix, scalarMeanCellFourBlock,
      ppObservableOrbitMatrix, nativeMeanCellBasis,
      AEObservableResponse.e0, AEObservableResponse.e1,
      CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] using h
  · exact observableOrbitMean_pq_reverse_eq_zero_of_odd hodd hrev hN ν hν _ _
  · exact observableOrbitMean_qp_reverse_eq_zero_of_odd hodd hrev hN ν hν _ _
  · have h := congrFun (congrFun
      (qqObservableOrbitMatrix_eq_scalar H hreflect htrans hN ν hν) i) j
    simpa [observableOrbitMeanCellMatrix, scalarMeanCellFourBlock,
      qqObservableOrbitMatrix, nativeMeanCellBasis,
      AEObservableResponse.e0, AEObservableResponse.e1,
      CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] using h

/-- Raw cumulative fourfold response at one fixed cutoff. -/
noncomputable def cumulativeRawOrbitMeanCellMatrix (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :=
  observableOrbitMeanCellMatrix D.π (cumulativeRawPhaseObservable D hfinite Ncut σ)
    hNcell ν hν

/-- One-copy cumulative fourfold response at the identical cutoff and cell. -/
noncomputable def cumulativeNormalizedOrbitMeanCellMatrix (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :=
  observableOrbitMeanCellMatrix D.π (cumulativeNormalizedPhaseObservable D hfinite Ncut σ)
    hNcell ν hν

/-- The raw cumulative fourfold matrix is scalar on both diagonal blocks. -/
theorem cumulativeRawOrbitMeanCellMatrix_eq_scalarFourBlock (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν =
      scalarMeanCellFourBlock
        (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν
          (Sum.inl 0) (Sum.inl 0))
        (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν
          (Sum.inr 0) (Sum.inr 0)) := by
  exact observableOrbitMeanCellMatrix_eq_scalarFourBlock
    (cumulativeRawPhaseObservable_reverse D hfinite Ncut σ)
    hreflect htrans hrev hNcell ν hν

/-- The one-copy cumulative fourfold matrix has the same exact block shape. -/
theorem cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν =
      scalarMeanCellFourBlock
        (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν
          (Sum.inl 0) (Sum.inl 0))
        (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν
          (Sum.inr 0) (Sum.inr 0)) := by
  exact observableOrbitMeanCellMatrix_eq_scalarFourBlock
    (cumulativeNormalizedPhaseObservable_reverse D hfinite Ncut σ)
    hreflect htrans hrev hNcell ν hν

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection GridTranspose
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoTranspose.DihedralObservable
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

local instance cumulativeDihedralOffsetProbability3 (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Nonnegativity of an arbitrary observable's weighted-cell quadratic. -/
theorem observableCentreResponse_quadratic_nonneg (H : FaceObservable)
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

/-- The zero trial gives the same mass-normalized flux bound for every
observable; no band or finite-range structure is imposed. -/
theorem observableCentreResponse_zeroTrial_qq_le (H : FaceObservable)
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

/-- Strict positivity survives fourfold averaging when the un transformed
representative has a strictly positive quadratic at the same datum. -/
theorem observableOrbitMean_quadratic_pos_of_positive (H : FaceObservable)
    (μ : Measure Environment) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hpos : 0 < centreResponse μ H hN ν hν P P) :
    0 < observableOrbitMean μ H hN ν hν P P := by
  have hR := observableCentreResponse_quadratic_nonneg
    (reflectObservable H) μ hN ν hν P
  have hT := observableCentreResponse_quadratic_nonneg
    (transposeObservable H) μ hN ν hν P
  have hQ := observableCentreResponse_quadratic_nonneg
    (transposeObservable (reflectObservable H)) μ hN ν hν P
  unfold observableOrbitMean
  linarith

/-- The zero-trial bound survives the same fourfold average, with no extra
constant and no change of mass. -/
theorem observableOrbitMean_zeroTrial_qq_le (H : FaceObservable)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q : EuclideanSpace ℝ (Fin 2)) :
    observableOrbitMean μ H hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  have h0 := observableCentreResponse_zeroTrial_qq_le H μ hN ν hν q
  have hR := observableCentreResponse_zeroTrial_qq_le
    (reflectObservable H) μ hN ν hν q
  have hT := observableCentreResponse_zeroTrial_qq_le
    (transposeObservable H) μ hN ν hν q
  have hQ := observableCentreResponse_zeroTrial_qq_le
    (transposeObservable (reflectObservable H)) μ hN ν hν q
  unfold observableOrbitMean
  have hn : 0 ≤ ν⁻¹ * ‖q‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _)
  linarith

/-- Positivity of the pure-flux coefficient of the native fourfold matrix. -/
theorem observableOrbitMeanCellMatrix_qq00_pos_of_positive (H : FaceObservable)
    (μ : Measure Environment) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hpos : 0 < centreResponse μ H hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0)
      (pair 0 CelisoTranspose.SquareOrbit.e0)) :
    0 < meanCellQQ00 (observableOrbitMeanCellMatrix μ H hN ν hν) := by
  exact observableOrbitMean_quadratic_pos_of_positive H μ hN ν hν _ hpos

/-- The local inverse-flux scale of any such fourfold matrix is at least the
mass.  This is a finite-cell zero-trial statement, not a global `s` claim. -/
theorem nu_le_observableOrbitMeanCellMatrix_inverseFlux (H : FaceObservable)
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hpos : 0 < centreResponse μ H hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0)
      (pair 0 CelisoTranspose.SquareOrbit.e0)) :
    ν ≤ meanCellInverseFlux (observableOrbitMeanCellMatrix μ H hN ν hν) := by
  have hbpos := observableOrbitMeanCellMatrix_qq00_pos_of_positive
    H μ hN ν hν hpos
  have hb := observableOrbitMean_zeroTrial_qq_le H μ hN ν hν
    CelisoTranspose.SquareOrbit.e0
  have hn : ‖(CelisoTranspose.SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    CelisoDuality.norm_native_e0
  have hb' : meanCellQQ00 (observableOrbitMeanCellMatrix μ H hN ν hν) ≤ ν⁻¹ := by
    simpa [meanCellQQ00, observableOrbitMeanCellMatrix, nativeMeanCellBasis, hn] using hb
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa [meanCellInverseFlux] using hi

/-- Exact potential/inverse-flux/defect identity for a positive fourfold
pure-flux coefficient. -/
theorem observableOrbitMeanCellMatrix_pp00_eq_inverseFlux_defect
    (H : FaceObservable) (μ : Measure Environment)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hpos : 0 < centreResponse μ H hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0)
      (pair 0 CelisoTranspose.SquareOrbit.e0)) :
    meanCellPP00 (observableOrbitMeanCellMatrix μ H hN ν hν) =
      meanCellInverseFlux (observableOrbitMeanCellMatrix μ H hN ν hν) *
        (1 + meanCellDefect (observableOrbitMeanCellMatrix μ H hN ν hν) / 2) := by
  apply meanCellPP00_eq_inverseFlux_mul_one_add_defect_half
  exact ne_of_gt (observableOrbitMeanCellMatrix_qq00_pos_of_positive
    H μ hN ν hν hpos)

/-- Raw cumulative fourfold pure-flux coercivity. -/
theorem cumulativeRawOrbitMeanCellMatrix_qq00_pos (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 < meanCellQQ00 (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  apply observableOrbitMeanCellMatrix_qq00_pos_of_positive
  exact centreResponse_fixedPhase_qq00_pos
    (cumulativeRawAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν

/-- One-copy cumulative fourfold pure-flux coercivity. -/
theorem cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 < meanCellQQ00 (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  apply observableOrbitMeanCellMatrix_qq00_pos_of_positive
  exact centreResponse_fixedPhase_qq00_pos
    (cumulativeAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν

/-- Raw mass normalization at every finite cutoff and square size. -/
theorem nu_le_cumulativeRawOrbitMeanCell_inverseFlux (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    ν ≤ meanCellInverseFlux (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  apply nu_le_observableOrbitMeanCellMatrix_inverseFlux
  exact centreResponse_fixedPhase_qq00_pos
    (cumulativeRawAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν

/-- One-copy mass normalization on the identical carrier and cell. -/
theorem nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    ν ≤ meanCellInverseFlux (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) := by
  apply nu_le_observableOrbitMeanCellMatrix_inverseFlux
  exact centreResponse_fixedPhase_qq00_pos
    (cumulativeAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν

/-- Exact raw-minus-one-copy pressure correction for the fourfold matrices. -/
theorem cumulativeOrbitMeanCellPressure_correction (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    meanCellPressure (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellPressure (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) =
    (meanCellDefect (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellDefect (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) / 2 :=
  meanCellPressure_sub_eq_defect_sub_div_two _ _

/-- Exact raw-minus-one-copy inverse-flux formula, retaining both literal
finite-cell flux coefficients in the denominator. -/
theorem cumulativeOrbitMeanCellInverseFlux_correction (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    meanCellInverseFlux (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellInverseFlux (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) =
    (meanCellQQ00 (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) -
      meanCellQQ00 (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) /
    (meanCellQQ00 (cumulativeRawOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν) *
      meanCellQQ00 (cumulativeNormalizedOrbitMeanCellMatrix D hfinite Ncut σ hNcell ν hν)) := by
  apply meanCellInverseFlux_sub
  · exact ne_of_gt (cumulativeRawOrbitMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν)
  · exact ne_of_gt (cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν)

/-- Pressure and defect of the displayed scalar block, with no small-defect
expansion or discarded higher-order term. -/
theorem meanCellDefect_scalarMeanCellFourBlock (a b : ℝ) :
    meanCellDefect (scalarMeanCellFourBlock a b) = 2 * (a * b - 1) := by
  simp [meanCellDefect, meanCellPressure, meanCellPP00, meanCellQQ00,
    scalarMeanCellFourBlock]

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral
