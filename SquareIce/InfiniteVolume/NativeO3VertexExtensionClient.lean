import SquareIce.InfiniteVolume.NativeO3VertexExtension

set_option warningAsError true

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3VertexExtensionClient

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension

noncomputable section

local instance clientNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance clientNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance clientOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

example (U : Rect) (v : Vertex U) : localVertexDisplacement U v =
    ((v.1.val : ℤ),(v.2.val : ℤ)) := rfl

example (U : Rect) (θ : GridOffset U) (x : Lattice) (v : Vertex U) :
    vertexIncidenceWeight U θ x v =
      if θ = offsetCast U x + FiniteRangeJointField.vertexResidue U v
      then vertexWeight U v else 0 := rfl

example (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U) :
    0 ≤ vertexIncidenceWeight U θ x v := by
  exact vertexIncidenceWeight_nonneg U θ x v

example (U : Rect) (θ : GridOffset U) (x : Lattice) :
    (∑ v : Vertex U, vertexIncidenceWeight U θ x v) = 1 := by
  exact sum_vertexIncidenceWeight U θ x

example (U : Rect) (θ : GridOffset U)
    (x : Lattice) (v : Vertex U)
    (h : θ = offsetCast U x+FiniteRangeJointField.vertexResidue U v) :
    cellAnchor U θ (x-localVertexDisplacement U v) =
      x-localVertexDisplacement U v := by
  exact cellAnchor_at_incidentVertex U θ x v h

example (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalVertexValue G U Φ a x =
      ∑ v : Vertex U, vertexIncidenceWeight U a.2 x v *
        Φ (augmentedCellFaceData G U a (x-localVertexDisplacement U v)) v := rfl

example
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (a : Ω × GridOffset U)
    (x : Lattice) :
    augmentedLocalVertexValue G U Φ a x ^ 2 ≤
      augmentedLocalVertexValue G U (fun g v => (Φ g v)^2) a x := by
  exact augmentedLocalVertexValue_sq_le G U Φ a x

example
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → Vertex U → ℝ) (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U Φ a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, (area U)⁻¹*∑ v : Vertex U,
        vertexWeight U v*Φ (augmentedCellFaceData G U a 0) v
          ∂(law D).prod (offsetLaw U) := by
  exact integral_augmentedLocalVertexValue D G hrange U Φ x

example
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (Φ : (Face U → ℝ) → Vertex U → ℝ) (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U Φ a x ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, vertexInner U (Φ (augmentedCellFaceData G U a 0))
        (Φ (augmentedCellFaceData G U a 0)) ∂(law D).prod (offsetLaw U) := by
  exact integral_augmentedLocalVertexValue_sq_le D G hrange U Φ x

example
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (z x : Lattice)
    (a : Ω × GridOffset U) :
    augmentedLocalVertexValue G U Φ (augmentedJointTranslate U z a) (x-z) =
      augmentedLocalVertexValue G U Φ a x := by
  exact augmentedLocalVertexValue_translate G U Φ z x a

example
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ) (x : Lattice),
      (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
      let μ := (law D).prod (offsetLaw U)
      (∫ a, augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P)
        a x ^ 2 ∂μ) +
      (∫ a, augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s)
        a x ^ 2 ∂μ) ≤ C*s^8 := by
  exact exists_nativeExtendedBaseDensitySq_bound D E hradius hcross S L hL

example (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    canonicalEnergyDensity U g P =
      let F := localGradient U 1 one_pos g P
      let R := localResidual U 1 one_pos g P
      fun v => cellProductDensity U F F v + cellProductDensity U R R v := rfl

example (U : Rect) (g : Face U → ℝ) (P : Datum2) (s : ℝ) :
    canonicalDifferenceDensity U g P s =
      let Z := localGradient U 1 one_pos g P-localResidual U 1 one_pos g P
      fun v => s⁻¹*cellProductDensity U Z Z v := rfl

example
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (P : Datum2) (x : Lattice) :
    (∫ a, augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P)
      a x ∂(law D).prod (offsetLaw U)) =
      ∫ a, inner ℝ P (CelisoDuality.cellCoarse U
        (augmentedCellFaceData G U a 0) 1 one_pos P) ∂(law D).prod (offsetLaw U) := by
  exact integral_augmentedEnergyDensity_eq_coarse D G hrange U P x

example
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (P : Datum2) {s : ℝ} (hs : 0 < s) (x : Lattice) :
    s*(∫ a, augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s)
      a x ∂(law D).prod (offsetLaw U)) =
      (∫ a, augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P)
      a x ∂(law D).prod (offsetLaw U)) -
      2*inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  exact mul_integral_augmentedDifferenceDensity_eq_sub D G hrange U P hs x

example
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite)
    (U : Rect) (p : EuclideanSpace ℝ (Fin 2)) {s δ : ℝ}
    (hs : 0 < s) (x : Lattice)
    (hRate : |(∫ a, inner ℝ (FiniteCell.pair p (s • p))
        (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0)
          1 one_pos (FiniteCell.pair p (s • p))) ∂(law D).prod (offsetLaw U)) -
      2*s*‖p‖^2| ≤ s*δ) :
    let P := FiniteCell.pair p (s • p)
    let μ := (law D).prod (offsetLaw U)
    (∫ a, augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s)
      a x ∂μ) ≤ δ ∧
    |(∫ a, augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P)
      a x ∂μ)-2*s*‖p‖^2| ≤ s*δ := by
  exact augmentedDensity_mean_bounds_of_coarse_rate D G hrange U p hs x hRate

end
end SquareIce.InfiniteVolume.NativeO3VertexExtensionClient
