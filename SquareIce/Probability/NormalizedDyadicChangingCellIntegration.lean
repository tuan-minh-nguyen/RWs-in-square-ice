import SquareIce.Probability.NormalizedDyadicChangingCell
import SquareIce.InfiniteVolume.CellHeightContinuity

/-!
# Integrated changing-cell moments for normalized dyadic bands

This module upgrades the Wave 69 pointwise changing-cell bound in two steps.
First, finite-dimensional normal-equation matrices prove continuity of the
actual local primal minimizer in its cell face data.  Finite discrete grid
offsets then give joint environment/offset measurability, without inventing a
`FiniteRangeFaceField`.  Second, the literal pointwise fourth-energy estimate
is integrated over the existing independent environment/offset probability
law.  The actual band's component-finiteness premise remains explicit.

No finite global range or support, scale series, qhtail, Moser iteration,
ungradiented summability, tightness, qip, or MainMomentStatement is claimed.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory
open SquareIce Components CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification

namespace SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

private def edgeEvaluation (U : Rect) (e : Rect.Edge U) :
    Rect.EdgeField U →ₗ[ℝ] ℝ where
  toFun F := F e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_fourthEnergy_localGradient_at_one
    (U : Rect) (P : Datum2) :
    Continuous (fun g : Rect.Face U → ℝ =>
      Rect.fourthEnergy U (localGradient U 1 one_pos g P)) := by
  have hV := continuous_localGradient_streamOperator U 1 one_pos P
  unfold Rect.fourthEnergy Rect.horizontalFourthEnergy Rect.verticalFourthEnergy
  apply continuous_const.mul
  apply Continuous.add
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul
      (((edgeEvaluation U (Sum.inl e)).continuous_of_finiteDimensional.comp hV).pow 4)
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul
      (((edgeEvaluation U (Sum.inr e)).continuous_of_finiteDimensional.comp hV).pow 4)

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance changingNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance changingNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance changingEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance changingEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance changingPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance changingPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩

/-- Joint environment/offset measurability of the Wave 69 bounded changing-cell data. -/
theorem measurable_boundedCovariantCellFaceData_joint
    (G : BoundedCovariantFaceField) (U : Rect) (x : Lattice) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantCellFaceData G U a x) := by
  classical
  apply measurable_pi_lambda
  intro f
  have heq : (fun a : Environment × GridOffset U =>
      boundedCovariantCellFaceData G U a x f) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        boundedCovariantCellFaceData G U (a.1, θ) x f else 0) := by
    funext a
    simp
  rw [heq]
  apply Finset.measurable_sum
  intro θ _
  have hs : MeasurableSet {a : Environment × GridOffset U | a.2 = θ} := by
    change MeasurableSet ((Prod.snd : Environment × GridOffset U → GridOffset U) ⁻¹' {θ})
    exact (measurableSet_singleton θ).preimage measurable_snd
  exact Measurable.ite hs
    ((measurable_pi_apply f).comp
      ((measurable_boundedCovariantCellFaceData_fixedOffset G U θ x).comp measurable_fst))
    measurable_const

/-- The actual local primal minimizer is jointly measurable, via its finite-dimensional normal equation. -/
theorem measurable_boundedCovariantLocalPrimalMinimizer_joint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      localPrimalMinimizer U ν hν (boundedCovariantCellFaceData G U a 0) P) := by
  exact (continuous_localPrimalMinimizer_streamOperator U ν hν P).measurable.comp
    (measurable_boundedCovariantCellFaceData_joint G U 0)

/-- Joint measurability of the literal fourth energy of the changing-cell minimizing field. -/
theorem measurable_fourthEnergy_boundedCovariantCellData_at_one
    (G : BoundedCovariantFaceField) (U : Rect) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData G U a 0) P)) := by
  exact (continuous_fourthEnergy_localGradient_at_one U P).measurable.comp
    (measurable_boundedCovariantCellFaceData_joint G U 0)

end
end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

local instance changingNeZeroM₂ (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance changingNeZeroN₂ (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance changingOffsetProbability₂ (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance changingJointProbability₂ (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- The pointwise estimate makes the changing-cell fourth energy integrable under the independent joint law. -/
theorem integrable_fourthEnergy_boundedCovariantCellData_at_one
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData G U a 0)
        (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))))
      (jointLaw D U) := by
  apply Integrable.of_bound
    (measurable_fourthEnergy_boundedCovariantCellData_at_one G U _).aestronglyMeasurable
    (50 * Rect.area U * s ^ 4)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (Rect.fourthEnergy_nonneg _ _)]
  exact fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq G U a i s hs hsC

/-- Integrated changing-cell fourth-moment/area bound at any admissible fixed amplitude. -/
theorem integral_fourthEnergy_boundedCovariantCellData_at_one_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    (∫ a : Environment × GridOffset U,
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData G U a 0)
        (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
      ∂jointLaw D U) ≤ 50 * Rect.area U * s ^ 4 := by
  calc
    _ ≤ ∫ _ : Environment × GridOffset U, 50 * Rect.area U * s ^ 4 ∂jointLaw D U := by
      apply integral_mono
        (integrable_fourthEnergy_boundedCovariantCellData_at_one D G U i s hs hsC)
        (integrable_const _)
      intro a
      exact fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq G U a i s hs hsC
    _ = _ := by
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Integrated bound sourced from the actual normalized dyadic band at its canonical amplitude. -/
theorem integral_fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (U : Rect) (i : Axis) :
    (∫ a : Environment × GridOffset U,
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0)
        (FullPlaneWalk.coordinateDatum i
          (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ))))
      ∂jointLaw D U) ≤
        50 * Rect.area U * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  exact integral_fourthEnergy_boundedCovariantCellData_at_one_le
    D (dyadicNormalizedFaceField D hfinite n) U i (dyadicCellAmplitude D hfinite n)
    (one_le_dyadicCellAmplitude D hfinite n)
    (two_mul_bound_le_dyadicCellAmplitude D hfinite n)

/-- Square-cell integrated bound with the literal area N² and the actual band amplitude. -/
theorem integral_fourthEnergy_dyadicNormalizedSquareCell_canonicalAmplitude
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n N : ℕ) (hN : 0 < N) (i : Axis) :
    (∫ a : Environment × GridOffset (squareRect N hN),
      Rect.fourthEnergy (squareRect N hN) (localGradient (squareRect N hN) 1 one_pos
        (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n)
          (squareRect N hN) a 0)
        (FullPlaneWalk.coordinateDatum i
          (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ))))
      ∂jointLaw D (squareRect N hN)) ≤
        50 * (N : ℝ) ^ 2 * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  rw [← FullPlaneWalk.area_squareRect N hN]
  exact integral_fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
    D hfinite n (squareRect N hN) i

end
