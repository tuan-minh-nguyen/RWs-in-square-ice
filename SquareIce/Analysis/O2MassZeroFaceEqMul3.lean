import SquareIce.Analysis.O2ForwardProjection

set_option warningAsError true

/-!
# The full four-face mass-zero stream response and `eq:mul3`

The massive forward gradients converge strongly to an orthogonal projection.
All four oriented face components are signed or translated copies of the two
forward components, so the same strong limit constructs the full physical
mass-zero face response. We prove its translation covariance and pass the
mass-uniform `L²` multiplier estimate to the limit. Summing the four
translated differences gives `eq:mul3` for that response.

No mass-zero kernel summability, periodicity, spectral-support restriction,
or operator-norm approximation is used.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2
open SquareIce.MassiveHeat

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-- Reassemble the two ordinary forward differences as the four literal
oriented face components. The signs and translations are exactly those of
`phaseComponent`; no alternate gradient is introduced. -/
noncomputable def faceOfForward (D : StationaryModel) :
    PiLp 2 (fun _ : Fin 2 => phaseH D) →L[ℂ]
      PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (SquareIce.Stream.faceScale : ℂ) •
        (PiLp.proj 2 (fun _ : Fin 2 => phaseH D) 0),
      (SquareIce.Stream.faceScale : ℂ) •
        (phaseTranslate D (step 0)).comp
          (PiLp.proj 2 (fun _ : Fin 2 => phaseH D) 1),
      (-(SquareIce.Stream.faceScale : ℂ)) •
        (phaseTranslate D (step 1)).comp
          (PiLp.proj 2 (fun _ : Fin 2 => phaseH D) 0),
      (-(SquareIce.Stream.faceScale : ℂ)) •
        (PiLp.proj 2 (fun _ : Fin 2 => phaseH D) 1)])

@[simp] lemma faceOfForward_zero (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    faceOfForward D Y 0 = (SquareIce.Stream.faceScale : ℂ) • Y 0 := rfl

@[simp] lemma faceOfForward_one (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    faceOfForward D Y 1 = (SquareIce.Stream.faceScale : ℂ) •
      phaseTranslate D (step 0) (Y 1) := rfl

@[simp] lemma faceOfForward_two (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    faceOfForward D Y 2 = (-(SquareIce.Stream.faceScale : ℂ)) •
      phaseTranslate D (step 1) (Y 0) := rfl

@[simp] lemma faceOfForward_three (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    faceOfForward D Y 3 = (-(SquareIce.Stream.faceScale : ℂ)) • Y 1 := rfl

/-- At positive mass, the reassembly is definitionally the original four-face
operator applied to the same scalar function. -/
theorem faceOfForward_forwardGradient (D : StationaryModel) (u : phaseH D) :
    faceOfForward D (forwardGradient D u) = phaseFaceMap D u := by
  apply PiLp.ext
  intro k
  fin_cases k <;> rfl

/-- Canonical mass-zero full face response for the first stream source. -/
noncomputable def massZeroFaceOne (D : StationaryModel) (ψ : phaseH D) :
    PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  faceOfForward D ((forwardGradient D).range.topologicalClosure.starProjection
    (streamCurrentOne D ψ))

/-- Canonical mass-zero full face response for the second stream source. -/
noncomputable def massZeroFaceTwo (D : StationaryModel) (ψ : phaseH D) :
    PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  faceOfForward D ((forwardGradient D).range.topologicalClosure.starProjection
    (streamCurrentTwo D ψ))

/-- Strong nonperiodic `L²` convergence of the complete first four-face
corrector to its mass-zero response. -/
theorem tendsto_massZeroFaceOne (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    Tendsto (fun n => phaseFaceMap D (streamCorrectorOne D 2 (m n) ψ)) atTop
      (𝓝 (massZeroFaceOne D ψ)) := by
  have h := (faceOfForward D).continuous.tendsto
    ((forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D ψ)) |>.comp
    (tendsto_forwardGradient_streamCorrectorOne D m hm hm0 ψ)
  simpa only [Function.comp_def, faceOfForward_forwardGradient,
    massZeroFaceOne] using h

/-- Strong nonperiodic `L²` convergence of the complete second four-face
corrector to its mass-zero response. -/
theorem tendsto_massZeroFaceTwo (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    Tendsto (fun n => phaseFaceMap D (streamCorrectorTwo D 2 (m n) ψ)) atTop
      (𝓝 (massZeroFaceTwo D ψ)) := by
  have h := (faceOfForward D).continuous.tendsto
    ((forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D ψ)) |>.comp
    (tendsto_forwardGradient_streamCorrectorTwo D m hm hm0 ψ)
  simpa only [Function.comp_def, faceOfForward_forwardGradient,
    massZeroFaceTwo] using h

/-- The full mass-zero first response retains the physical `sqrt 5` bound. -/
theorem norm_massZeroFaceOne_le (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    ‖massZeroFaceOne D ψ‖ ≤ Real.sqrt 5 * ‖ψ‖ := by
  apply le_of_tendsto' (tendsto_massZeroFaceOne D m hm hm0 ψ).norm
  intro n
  exact norm_phaseFaceMap_streamCorrectorOne_le_sqrt_five D (hm n) ψ

/-- The full mass-zero second response retains the physical `sqrt 5` bound. -/
theorem norm_massZeroFaceTwo_le (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    ‖massZeroFaceTwo D ψ‖ ≤ Real.sqrt 5 * ‖ψ‖ := by
  apply le_of_tendsto' (tendsto_massZeroFaceTwo D m hm hm0 ψ).norm
  intro n
  exact norm_phaseFaceMap_streamCorrectorTwo_le_sqrt_five D (hm n) ψ

/-- Positive-mass whole-vector covariance, used only to identify the limit. -/
theorem phaseFaceTranslate_streamCorrectorOne (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (a : Lattice) (ψ : phaseH D) :
    phaseFaceTranslateLp D 2 a (phaseFaceMap D (streamCorrectorOne D 2 μ ψ)) =
      phaseFaceMap D (streamCorrectorOne D 2 μ (translateLp D 2 a ψ)) := by
  apply PiLp.ext
  intro k
  exact translate_phaseComponentLp_streamCorrectorOne D 2 hμ a k ψ

/-- Positive-mass whole-vector covariance for the second source. -/
theorem phaseFaceTranslate_streamCorrectorTwo (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (a : Lattice) (ψ : phaseH D) :
    phaseFaceTranslateLp D 2 a (phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)) =
      phaseFaceMap D (streamCorrectorTwo D 2 μ (translateLp D 2 a ψ)) := by
  apply PiLp.ext
  intro k
  exact translate_phaseComponentLp_streamCorrectorTwo D 2 hμ a k ψ

/-- The canonical first mass-zero response is covariant for the original
checkerboard-augmented action. -/
theorem phaseFaceTranslate_massZeroFaceOne (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (a : Lattice) (ψ : phaseH D) :
    phaseFaceTranslateLp D 2 a (massZeroFaceOne D ψ) =
      massZeroFaceOne D (translateLp D 2 a ψ) := by
  apply tendsto_nhds_unique
    ((phaseFaceTranslateLp D 2 a).continuous.tendsto _ |>.comp
      (tendsto_massZeroFaceOne D m hm hm0 ψ))
  simpa only [Function.comp_def, phaseFaceTranslate_streamCorrectorOne _ (hm _)] using
    tendsto_massZeroFaceOne D m hm hm0 (translateLp D 2 a ψ)

/-- The second mass-zero response has the same augmented-action covariance. -/
theorem phaseFaceTranslate_massZeroFaceTwo (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (a : Lattice) (ψ : phaseH D) :
    phaseFaceTranslateLp D 2 a (massZeroFaceTwo D ψ) =
      massZeroFaceTwo D (translateLp D 2 a ψ) := by
  apply tendsto_nhds_unique
    ((phaseFaceTranslateLp D 2 a).continuous.tendsto _ |>.comp
      (tendsto_massZeroFaceTwo D m hm hm0 ψ))
  simpa only [Function.comp_def, phaseFaceTranslate_streamCorrectorTwo _ (hm _)] using
    tendsto_massZeroFaceTwo D m hm hm0 (translateLp D 2 a ψ)

/-- A translated difference of the first mass-zero response is the response of
the same translated input difference. -/
theorem phaseFaceDifference_massZeroFaceOne (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (a : Lattice) (ψ : phaseH D) :
    phaseFaceDifferenceLp D 2 a (massZeroFaceOne D ψ) =
      massZeroFaceOne D (translateLp D 2 a ψ - ψ) := by
  apply tendsto_nhds_unique
    ((phaseFaceDifferenceLp D 2 a).continuous.tendsto _ |>.comp
      (tendsto_massZeroFaceOne D m hm hm0 ψ))
  apply (tendsto_massZeroFaceOne D m hm hm0
    (translateLp D 2 a ψ - ψ)).congr'
  exact Eventually.of_forall fun n => by
    simpa only [Function.comp_def, phaseFaceMapLp_two] using
      (phaseFaceDifference_streamCorrectorOne D 2 (hm n) a ψ).symm

/-- The corresponding translated-difference identity for the second response. -/
theorem phaseFaceDifference_massZeroFaceTwo (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (a : Lattice) (ψ : phaseH D) :
    phaseFaceDifferenceLp D 2 a (massZeroFaceTwo D ψ) =
      massZeroFaceTwo D (translateLp D 2 a ψ - ψ) := by
  apply tendsto_nhds_unique
    ((phaseFaceDifferenceLp D 2 a).continuous.tendsto _ |>.comp
      (tendsto_massZeroFaceTwo D m hm hm0 ψ))
  apply (tendsto_massZeroFaceTwo D m hm hm0
    (translateLp D 2 a ψ - ψ)).congr'
  exact Eventually.of_forall fun n => by
    simpa only [Function.comp_def, phaseFaceMapLp_two] using
      (phaseFaceDifference_streamCorrectorTwo D 2 (hm n) a ψ).symm

/-- **Mass-zero physical `L²` `eq:mul3`, first stream source.** Every term is
the norm of the full literal four-face vector under the original augmented
translation, and the right side is the manuscript's summed input seminorm. -/
theorem massZeroFaceEqMul3One (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D 2 (directionVector a) (massZeroFaceOne D ψ)‖) ≤
      Real.sqrt 5 * nearestNeighbourInputSeminorm D 2 ψ := by
  unfold nearestNeighbourInputSeminorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  rw [phaseFaceDifference_massZeroFaceOne D m hm hm0]
  exact norm_massZeroFaceOne_le D m hm hm0 _

/-- **Mass-zero physical `L²` `eq:mul3`, second stream source.** -/
theorem massZeroFaceEqMul3Two (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D 2 (directionVector a) (massZeroFaceTwo D ψ)‖) ≤
      Real.sqrt 5 * nearestNeighbourInputSeminorm D 2 ψ := by
  unfold nearestNeighbourInputSeminorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  rw [phaseFaceDifference_massZeroFaceTwo D m hm hm0]
  exact norm_massZeroFaceTwo_le D m hm hm0 _

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
