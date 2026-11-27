/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDihedralModel

/-!
# Direct residual comparison for a transposed saturated band

On a transpose-invariant stationary law, an all-odd seed-saturated actual band
has an explicitly transposed, phase-reanchored representative.  Its seeds are
affine rather than literally involutive.  Reindexing by the inverse affine map
makes this representative seed-saturated again without changing its value.

The direct fair-phase defect identity and exact oriented cell transposition
then give an equality of normalized augmented local-difference energies after
swapping datum coordinates.  The transposed band's physical residual defect
is bounded by the original band's fair-phase centre response with the original
datum subtraction.  This is not same-marked-cell isotropy: the marked data and
the datum both change.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open TorusLimit

noncomputable section

local instance dihedralComparisonOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The inverse of the affine old-seed map `i ↦ swap (i-d)`, where `d` is the
even transposition-anchor displacement. -/
def transpositionSeedEquiv (σ : Phase) : OddFaceIndex ≃ OddFaceIndex where
  toFun j := ⟨swapPoint j.1 + transpositionAnchorDisplacement σ,
    (ComponentTranslation.oddFace_add_iff
      (evenFace_transpositionAnchorDisplacement σ)).2
      ((oddFace_swapPoint j.1).2 j.2)⟩
  invFun i := ⟨swapPoint (i.1 - transpositionAnchorDisplacement σ),
    (oddFace_swapPoint _).2 (ActualBandData.oddFace_sub_of_even i.2
      (evenFace_transpositionAnchorDisplacement σ))⟩
  left_inv i := by
    apply Subtype.ext
    change swapPoint (swapPoint i.1 + transpositionAnchorDisplacement σ -
      transpositionAnchorDisplacement σ) = i.1
    rw [add_sub_cancel_right, swapPoint_involutive]
  right_inv j := by
    apply Subtype.ext
    change swapPoint (swapPoint (j.1 - transpositionAnchorDisplacement σ)) +
      transpositionAnchorDisplacement σ = j.1
    rw [swapPoint_involutive, sub_add_cancel]

private lemma phaseDisplacement_transpositionAnchor (σ : Phase) :
    ActualBandData.phaseDisplacement σ (transpositionAnchorDisplacement σ) =
      transpositionAnchorDisplacement σ := by
  unfold ActualBandData.phaseDisplacement
  rw [phaseIncrement_eq_zero_of_even (evenFace_transpositionAnchorDisplacement σ)]
  simp

/-- The phase-transposed all-odd representative, reindexed back to the literal
seed at its index.  The reindexing does not relabel the original anisotropic
law; it acts only on the separate transposed marked family. -/
noncomputable def transposedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (_hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (σ : Phase) :
    AEActualBandData D OddFaceIndex :=
  (B.phaseTransposedData htrans σ).reindex (transpositionSeedEquiv σ)

/-- Reindexing the affine-transposed seeds really restores seed saturation. -/
theorem transposedSaturatedData_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (σ : Phase) :
    (transposedSaturatedData B hs htrans σ).IsSeedSaturated := by
  intro j
  change swapPoint (B.seed ((transpositionSeedEquiv σ) j) -
    ActualBandData.phaseDisplacement σ (transpositionAnchorDisplacement σ)) = j.1
  rw [phaseDisplacement_transpositionAnchor, hs]
  change swapPoint (swapPoint j.1 + transpositionAnchorDisplacement σ -
    transpositionAnchorDisplacement σ) = j.1
  rw [add_sub_cancel_right, swapPoint_involutive]

/-- The reindexed representative is still the literal oriented transpose of
the original actual local field, including its negative orientation sign. -/
theorem phaseValue_transposedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    (transposedSaturatedData B hs htrans σ).phaseValue σ x ω =
      -B.phaseValue σ (swapPoint x) (transposeEnvironment ω) := by
  change ((B.phaseTransposedData htrans σ).reindex
    (transpositionSeedEquiv σ)).phaseValue σ x ω = _
  unfold AEActualBandData.phaseValue
  rw [AEActualBandData.value_reindex]
  exact B.phaseValue_phaseTransposedData htrans σ x ω

private lemma phaseObservable_transposedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (σ : Phase) :
    phaseObservable (transposedSaturatedData B hs htrans σ) σ =
      phaseObservable (B.phaseTransposedData htrans σ) σ := by
  funext x ω
  change (transposedSaturatedData B hs htrans σ).phaseValue σ x ω =
    (B.phaseTransposedData htrans σ).phaseValue σ x ω
  rw [phaseValue_transposedSaturatedData, B.phaseValue_phaseTransposedData]

private lemma inner_transposeDatumAxis (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (transposeDatumAxis p) (transposeDatumAxis q) = inner ℝ p q := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, transposeDatumAxis, add_comm]

/-- Transposition preserves the datum pairing appearing in the direct `F-R`
identity; it is not discarded or replaced by an independent sign. -/
theorem inner_fst_snd_pairEquiv_transposeDatumAxis (P : Datum2) :
    inner ℝ (WithLp.fst (pairEquiv transposeDatumAxis P))
      (WithLp.snd (pairEquiv transposeDatumAxis P)) =
    inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  change inner ℝ (transposeDatumAxis (WithLp.fst P))
    (transposeDatumAxis (WithLp.snd P)) = _
  exact inner_transposeDatumAxis _ _

/-- Exact centre-response conversion between the two actual marked cell
configurations on the same law. -/
theorem centreResponse_transposedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse D.π
        (phaseObservable (transposedSaturatedData B hs htrans σ) σ)
        hN ν hν (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
      centreResponse D.π (phaseObservable B σ) hN ν hν P Q := by
  rw [phaseObservable_transposedSaturatedData]
  exact B.centreResponse_phaseTransposedData htrans htrans σ hN ν hν P Q

/-- The diagonal family conversion after fair-phase averaging.  This is not
by itself the fixed-band fair-phase response appearing in the direct defect. -/
theorem integral_phaseCentreResponse_transposedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ σ, centreResponse D.π
        (phaseObservable (transposedSaturatedData B hs htrans σ) σ)
        hN ν hν (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P)
        ∂phaseLaw) =
      ∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P P ∂phaseLaw := by
  apply integral_congr_ae
  exact ae_of_all _ (fun σ => centreResponse_transposedSaturatedData
    B hs htrans σ hN ν hν P P)



/-- **Fixed-phase actual local-energy comparison.**  The normalized `F-R`
energy of the reindexed transposed band at its matching phase and swapped
datum is exactly that of the original band.  Both sides use the same
environment law, square cell and uniform offset law. -/
theorem nu_mul_localDifferenceMoment_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * localDifferenceMoment (squareRect N hN)
        (phaseJointCellDataMap (transposedSaturatedData B hs htrans σ) σ
          (squareRect N hN) 0) (D.π.prod (offsetLaw (squareRect N hN))) ν hν
        (pairEquiv transposeDatumAxis P) =
      ν * localDifferenceMoment (squareRect N hN)
        (phaseJointCellDataMap B σ (squareRect N hN) 0)
        (D.π.prod (offsetLaw (squareRect N hN))) ν hν P := by
  rw [localDifference_moment_eq, localDifference_moment_eq]
  rw [← phaseCentreResponse_eq_jointCellQuadratic
      (transposedSaturatedData B hs htrans σ) D.π σ hN ν hν,
    ← phaseCentreResponse_eq_jointCellQuadratic B D.π σ hN ν hν]
  rw [centreResponse_transposedSaturatedData, inner_fst_snd_pairEquiv_transposeDatumAxis]

/-- The integrated diagonal local-energy comparison, with the phase displayed
explicitly to avoid confusing it with one fixed band's augmented energy. -/
theorem integral_nu_mul_localDifferenceMoment_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ σ, ν * localDifferenceMoment (squareRect N hN)
        (phaseJointCellDataMap (transposedSaturatedData B hs htrans σ) σ
          (squareRect N hN) 0) (D.π.prod (offsetLaw (squareRect N hN))) ν hν
        (pairEquiv transposeDatumAxis P) ∂phaseLaw) =
      ∫ σ, ν * localDifferenceMoment (squareRect N hN)
        (phaseJointCellDataMap B σ (squareRect N hN) 0)
        (D.π.prod (offsetLaw (squareRect N hN))) ν hν P ∂phaseLaw := by
  apply integral_congr_ae
  exact ae_of_all _ (fun σ => nu_mul_localDifferenceMoment_transposedSaturatedData
    B hs htrans σ hN ν hν P)

/-- Direct physical residual defect for each fixed transposed marked family.
The remaining fair-phase response integral is deliberately retained. -/
theorem augmentedResidualZ_sq_le_phaseCentreResponse_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue (transposedSaturatedData B hs htrans σ)
        (squareRect N hN) ν hν (pairEquiv transposeDatumAxis P) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      (∫ τ, centreResponse D.π
        (phaseObservable (transposedSaturatedData B hs htrans σ) τ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have h := augmentedResidualZ_sq_le_phaseCentreResponse
    (transposedSaturatedData B hs htrans σ)
    (transposedSaturatedData_isSeedSaturated B hs htrans σ)
    hN ν hν (pairEquiv transposeDatumAxis P) i x
  rw [inner_fst_snd_pairEquiv_transposeDatumAxis] at h
  exact h

/-- The precise additional compatibility needed to put the transposed direct
defect on the original band's fair-phase right-hand side.  Unlike the proved
fixed-phase conversion above, this is a retained hypothesis. -/
theorem augmentedResidualZ_sq_le_originalPhaseCentreResponse_of_fairPhase
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice)
    (hfair : (∫ τ, centreResponse D.π
        (phaseObservable (transposedSaturatedData B hs htrans σ) τ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) =
      ∫ τ, centreResponse D.π (phaseObservable B τ) hN ν hν P P ∂phaseLaw) :
    ν * (∫ a, (augmentedResidualZValue (transposedSaturatedData B hs htrans σ)
        (squareRect N hN) ν hν (pairEquiv transposeDatumAxis P) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      (∫ τ, centreResponse D.π (phaseObservable B τ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  rw [← hfair]
  exact augmentedResidualZ_sq_le_phaseCentreResponse_transposedSaturatedData
    B hs htrans σ hN ν hν P i x

end
end SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
