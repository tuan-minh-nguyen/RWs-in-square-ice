/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQjumpPositiveMassStatistics
import SquareIce.Probability.NormalizedDyadicChangingCellIntegration
import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

/-!
# Positive-mass cell statistics for actual bounded covariant cutoffs

The positive-mass constant-competitor estimate is applied to the literal
`BoundedCovariantFaceField` interface of the normalized dyadic bands.  The
integrated quantity is the fourth energy of the actual local minimizing
gradient under the existing independent environment/offset `jointLaw`; no
finite-range representative is fabricated.  The source amplitude is defined
from the native field bound and inverse mass, rather than being an arbitrary
parameter chosen independently of the estimate.

A concrete east-arrow square-ice stream perturbation supplies a nonconstant
client.  Neither that perturbation nor the dyadic estimate proves the paper's
radius decay, physical-scale comparison, scale summability, small-mass limit,
or QIP.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

local instance pmChangingNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance pmChangingNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance pmChangingEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance pmChangingEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance pmChangingPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance pmChangingPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance pmChangingOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance pmChangingJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- The amplitude made from the native requirements of the constant-competitor
estimate: it dominates `1`, twice the field bound, and `ν⁻¹`.  It is not an
independent physical-scale identification. -/
def positiveMassCellAmplitude (C ν : ℝ) : ℝ :=
  max (max 1 (2 * C)) ν⁻¹

lemma one_le_positiveMassCellAmplitude (C ν : ℝ) :
    1 ≤ positiveMassCellAmplitude C ν := by
  exact (le_max_left 1 (2 * C)).trans (le_max_left _ _)

lemma inv_le_positiveMassCellAmplitude (C ν : ℝ) :
    ν⁻¹ ≤ positiveMassCellAmplitude C ν := by
  exact le_max_right _ _

lemma two_mul_le_positiveMassCellAmplitude (C ν : ℝ) :
    2 * C ≤ positiveMassCellAmplitude C ν := by
  exact (le_max_right 1 (2 * C)).trans (le_max_left _ _)

lemma max_one_inv_le_positiveMassCellAmplitude (C ν : ℝ) :
    max 1 ν⁻¹ ≤ positiveMassCellAmplitude C ν := by
  exact max_le (one_le_positiveMassCellAmplitude C ν)
    (inv_le_positiveMassCellAmplitude C ν)

/-- Scalar fourth cell moment for the literal bounded-covariant field.  Its
integrand uses the actual minimizing gradient and the actual joint law. -/
noncomputable def boundedCovariantCoordinateFourthCellMoment
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis)
    (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ a : Environment × GridOffset U,
    Rect.fourthEnergy U (localGradient U ν hν
      (boundedCovariantCellFaceData G U a 0)
      (FullPlaneWalk.coordinateDatum i q)) ∂jointLaw D U

lemma boundedCovariantCoordinateFourthCellMoment_nonneg
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis)
    (q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ boundedCovariantCoordinateFourthCellMoment D G U ν hν i q := by
  exact integral_nonneg fun _ => Rect.fourthEnergy_nonneg _ _

private def fourthEnergyEvaluation (U : Rect) (e : Rect.Edge U) :
    Rect.EdgeField U →ₗ[ℝ] ℝ where
  toFun F := F e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_fourthEnergy_withLpFst (U : Rect) :
    Continuous (fun P : PairSpace (Rect.EdgeField U) =>
      Rect.fourthEnergy U (WithLp.fst P)) := by
  have hfst : Continuous (fun P : PairSpace (Rect.EdgeField U) => WithLp.fst P) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  unfold Rect.fourthEnergy Rect.horizontalFourthEnergy Rect.verticalFourthEnergy
  apply continuous_const.mul
  apply Continuous.add
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul
      (((fourthEnergyEvaluation U (Sum.inl e)).continuous_of_finiteDimensional.comp
        hfst).pow 4)
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul
      (((fourthEnergyEvaluation U (Sum.inr e)).continuous_of_finiteDimensional.comp
        hfst).pow 4)

/-- Joint measurability at every positive mass, obtained from the actual
finite-dimensional minimizing field rather than from a surrogate. -/
theorem measurable_fourthEnergy_boundedCovariantCellData
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) := by
  exact (continuous_fourthEnergy_withLpFst U).measurable.comp
    (measurable_boundedCovariantLocalPrimalMinimizer_joint G U ν hν P)

/-- Integrability follows from the exact pointwise inverse-mass estimate and
the probability joint law. -/
theorem integrable_fourthEnergy_boundedCovariantCellData_of_inv_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) :
    Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0)
        (FullPlaneWalk.coordinateDatum i
          (s • EuclideanSpace.single i (1 : ℝ))))) (jointLaw D U) := by
  apply Integrable.of_bound
    (measurable_fourthEnergy_boundedCovariantCellData G U ν hν _).aestronglyMeasurable
    (50 * Rect.area U * s ^ 8)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (Rect.fourthEnergy_nonneg _ _)]
  exact fourthEnergy_coordinateDatum_le_fifty_of_inv_le U ν hν
    (boundedCovariantCellFaceData G U a 0) i s G.bound
    (abs_boundedCovariantCellFaceData_le G U a 0) hs hsC

/-- The positive-mass `K*r²*sCell⁸` estimate on an actual bounded-covariant
field, with `K=50` and rectangle area `r²`. -/
theorem boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) :
    boundedCovariantCoordinateFourthCellMoment D G U ν hν i
        (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * Rect.area U * s ^ 8 := by
  unfold boundedCovariantCoordinateFourthCellMoment
  calc
    _ ≤ ∫ _a : Environment × GridOffset U,
        50 * Rect.area U * s ^ 8 ∂jointLaw D U := by
      apply integral_mono
      · exact integrable_fourthEnergy_boundedCovariantCellData_of_inv_le
          D G U ν hν i s hs hsC
      · exact integrable_const _
      · intro a
        exact fourthEnergy_coordinateDatum_le_fifty_of_inv_le U ν hν
          (boundedCovariantCellFaceData G U a 0) i s G.bound
          (abs_boundedCovariantCellFaceData_le G U a 0) hs hsC
    _ = 50 * Rect.area U * s ^ 8 := by simp

/-- At the amplitude determined by the actual field bound and inverse mass,
no additional source-size or small-mass compatibility hypothesis is needed. -/
theorem boundedCovariantCoordinateFourthCellMoment_canonicalAmplitude_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) :
    boundedCovariantCoordinateFourthCellMoment D G U ν hν i
      (positiveMassCellAmplitude G.bound ν • EuclideanSpace.single i (1 : ℝ)) ≤
        50 * Rect.area U * (positiveMassCellAmplitude G.bound ν) ^ 8 := by
  exact boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
    D G U ν hν i (positiveMassCellAmplitude G.bound ν)
    (max_one_inv_le_positiveMassCellAmplitude G.bound ν)
    (two_mul_le_positiveMassCellAmplitude G.bound ν)

/-- The same square-cell estimate with literal area `N²`. -/
theorem boundedCovariantCoordinateFourthCellMoment_square_canonicalAmplitude_le
    (D : StationaryModel) (G : BoundedCovariantFaceField)
    (N : ℕ) (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Axis) :
    boundedCovariantCoordinateFourthCellMoment D G (squareRect N hN) ν hν i
      (positiveMassCellAmplitude G.bound ν • EuclideanSpace.single i (1 : ℝ)) ≤
        50 * (N : ℝ) ^ 2 * (positiveMassCellAmplitude G.bound ν) ^ 8 := by
  rw [← FullPlaneWalk.area_squareRect N hN]
  exact boundedCovariantCoordinateFourthCellMoment_canonicalAmplitude_le
    D G (squareRect N hN) ν hν i

/-- Positive-mass estimate for the actual normalized dyadic cutoff at its
mass-compatible native amplitude. -/
theorem dyadicNormalizedFourthCellMoment_canonicalAmplitude_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (N : ℕ) (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Axis) :
    boundedCovariantCoordinateFourthCellMoment D
      (dyadicNormalizedFaceField D hfinite n) (squareRect N hN) ν hν i
      (positiveMassCellAmplitude
        (dyadicNormalizedFaceField D hfinite n).bound ν •
          EuclideanSpace.single i (1 : ℝ)) ≤
      50 * (N : ℝ) ^ 2 * (positiveMassCellAmplitude
        (dyadicNormalizedFaceField D hfinite n).bound ν) ^ 8 := by
  exact boundedCovariantCoordinateFourthCellMoment_square_canonicalAmplitude_le
    D (dyadicNormalizedFaceField D hfinite n) N hN ν hν i

end

end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial

/-- The physical nearest-neighbour east stream as bounded covariant face
rotation data.  This is a perturbation client, not the paper's dyadic height
cutoff construction. -/
def eastArrowStreamPerturbation : BoundedCovariantFaceField where
  toFun ω x := (InfiniteVolume.arrow 0 ω x : ℝ)
  measurable_toFun x := Int.cast_continuous.measurable.comp
    (InfiniteVolume.measurable_arrow 0 x)
  bound := 1
  norm_le ω x := by
    rcases InfiniteVolume.arrow_pm 0 ω x with h | h <;> simp [h]
  covariant z ω x := by simp

end SquareIce.ComponentBandBridge
