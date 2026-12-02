import SquareIce.InfiniteVolume.NativeO3StationaryCurrentMoments

/-!
# Canonical current/density cross-moments

The weak full-lattice `qlocal` identity is integrated on the native
joint environment/phase/offset law. Finite-range representatives justify
all integral/sum exchanges. The resulting exact identity relates the
test-weighted extended-minus-base density moment to the forward-gradient
current moment. Both actual canonical currents are instantiated, including
the literal `s⁻¹` normalization of the residual current.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3CanonicalCrossMoments

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence
open SquareIce.InfiniteVolume.NativeO3AdjointExtension
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.InfiniteVolume.NativeO3WeakQlocal
open SquareIce.InfiniteVolume.NativeO3StationaryCurrentMoments
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance canonicalCrossNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance canonicalCrossNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance canonicalCrossOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Integrate any exact weak native density/base/divergence identity. The
sums outside the integrals make the current/density cross-moments explicit.
Only the finite stencil and the fixed-point finite-range hypothesis are used. -/
theorem sum_test_mul_integral_augmentedLocalDensity_weak
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect)
    (d b : (Face U → ℝ) → Vertex U → ℝ) (V : (Face U → ℝ) → EdgeField U)
    (h : ∀ (a : Ω × GridOffset U) (x : Lattice),
      augmentedLocalVertexValue G U d a x = augmentedLocalVertexValue G U b a x +
        MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x)
    (η : Lattice → ℝ) (S : Finset Lattice)
    (hη : ∀ x, η x ≠ 0 → x ∈ S) :
    (∑ x ∈ divergenceTestStencil S, η x *
        (∫ a, augmentedLocalVertexValue G U d a x ∂(law D).prod (offsetLaw U))) =
      (∑ x ∈ divergenceTestStencil S, η x *
        (∫ a, augmentedLocalVertexValue G U b a x ∂(law D).prod (offsetLaw U))) +
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis, NativeO3WeakQlocal.forwardGradient η i x *
        (∫ a, augmentedLocalEdgeValue G U V i a x ∂(law D).prod (offsetLaw U)) := by
  let μ := (law D).prod (offsetLaw U)
  let T := divergenceTestStencil S
  have hid (x : Lattice) : Integrable (fun a => η x * augmentedLocalVertexValue G U d a x) μ :=
    (integrable_augmentedLocalVertexValue G hrange U d x).const_mul _
  have hib (x : Lattice) : Integrable (fun a => η x * augmentedLocalVertexValue G U b a x) μ :=
    (integrable_augmentedLocalVertexValue G hrange U b x).const_mul _
  have hiV (i : Axis) (x : Lattice) :
      Integrable (fun a => NativeO3WeakQlocal.forwardGradient η i x * augmentedLocalEdgeValue G U V i a x) μ :=
    (integrable_augmentedLocalEdgeValue_comp G hrange U V i x (fun z => z)).const_mul _
  have hleft : (∫ a, ∑ x ∈ T, η x * augmentedLocalVertexValue G U d a x ∂μ) =
      ∑ x ∈ T, η x * (∫ a, augmentedLocalVertexValue G U d a x ∂μ) := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro x _
      exact hid x
  have hbase : (∫ a, ∑ x ∈ T, η x * augmentedLocalVertexValue G U b a x ∂μ) =
      ∑ x ∈ T, η x * (∫ a, augmentedLocalVertexValue G U b a x ∂μ) := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro x _
      exact hib x
  have hcurrent : (∫ a, ∑ x ∈ T, ∑ i : Axis,
      NativeO3WeakQlocal.forwardGradient η i x * augmentedLocalEdgeValue G U V i a x ∂μ) =
      ∑ x ∈ T, ∑ i : Axis, NativeO3WeakQlocal.forwardGradient η i x *
        (∫ a, augmentedLocalEdgeValue G U V i a x ∂μ) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro i _
        exact hiV i x
    · intro x _
      exact by
        apply integrable_finsetSum
        intro i _
        exact hiV i x
  change (∑ x ∈ T, η x * (∫ a, augmentedLocalVertexValue G U d a x ∂μ)) = _
  rw [← hleft, ← hbase, ← hcurrent]
  calc
    _ = ∫ a, ((∑ x ∈ T, η x * augmentedLocalVertexValue G U b a x) +
        ∑ x ∈ T, ∑ i : Axis,
          NativeO3WeakQlocal.forwardGradient η i x * augmentedLocalEdgeValue G U V i a x) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => augmentedLocalDensity_weak G U d b V h a η S hη
    _ = _ := by
      apply integral_add
      · apply integrable_finsetSum
        intro x _
        exact hib x
      · apply integrable_finsetSum
        intro x _
        apply integrable_finsetSum
        intro i _
        exact hiV i x

/-- The exact current/density defect cross-moment. Subtracting the base
channel leaves the same forward-gradient current pairing; no independence or
pointwise solenoidal hypothesis is introduced. -/
theorem sum_test_mul_integral_augmentedLocalDensity_sub_base
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect)
    (d b : (Face U → ℝ) → Vertex U → ℝ) (V : (Face U → ℝ) → EdgeField U)
    (h : ∀ (a : Ω × GridOffset U) (x : Lattice),
      augmentedLocalVertexValue G U d a x = augmentedLocalVertexValue G U b a x +
        MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x)
    (η : Lattice → ℝ) (S : Finset Lattice)
    (hη : ∀ x, η x ≠ 0 → x ∈ S) :
    (∑ x ∈ divergenceTestStencil S, η x *
        (∫ a, (augmentedLocalVertexValue G U d a x - augmentedLocalVertexValue G U b a x)
          ∂(law D).prod (offsetLaw U))) =
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis, NativeO3WeakQlocal.forwardGradient η i x *
        (∫ a, augmentedLocalEdgeValue G U V i a x ∂(law D).prod (offsetLaw U)) := by
  let μ := (law D).prod (offsetLaw U)
  have hweak := sum_test_mul_integral_augmentedLocalDensity_weak
    D G hrange U d b V h η S hη
  have hsub (x : Lattice) :
      (∫ a, (augmentedLocalVertexValue G U d a x - augmentedLocalVertexValue G U b a x) ∂μ) =
        (∫ a, augmentedLocalVertexValue G U d a x ∂μ) -
          ∫ a, augmentedLocalVertexValue G U b a x ∂μ :=
    integral_sub (integrable_augmentedLocalVertexValue G hrange U d x)
      (integrable_augmentedLocalVertexValue G hrange U b x)
  change (∑ x ∈ divergenceTestStencil S, η x *
    (∫ a, (augmentedLocalVertexValue G U d a x - augmentedLocalVertexValue G U b a x) ∂μ)) = _
  simp_rw [hsub]
  calc
    _ = (∑ x ∈ divergenceTestStencil S, η x *
          (∫ a, augmentedLocalVertexValue G U d a x ∂μ)) -
        ∑ x ∈ divergenceTestStencil S, η x *
          (∫ a, augmentedLocalVertexValue G U b a x ∂μ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [hweak]; ring

/-- Both actual canonical `qdens` defect moments pair exactly with their
canonical currents against every finitely supported deterministic test. The
second identity uses `canonicalResidualCurrent U g P s` without changing its
`s⁻¹` prefactor. -/
theorem sum_test_mul_integral_canonicalExtendedDensity_sub_base
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (hU : U.m = U.n) (P : Datum2) (s : ℝ)
    (η : Lattice → ℝ) (S : Finset Lattice)
    (hη : ∀ x, η x ≠ 0 → x ∈ S) :
    ((∑ x ∈ divergenceTestStencil S, η x *
        (∫ a, (augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P) a x -
          augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P) a x)
          ∂(law D).prod (offsetLaw U))) =
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis, NativeO3WeakQlocal.forwardGradient η i x *
        (∫ a, augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) i a x
          ∂(law D).prod (offsetLaw U))) ∧
    ((∑ x ∈ divergenceTestStencil S, η x *
        (∫ a, (augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x -
          augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s) a x)
          ∂(law D).prod (offsetLaw U))) =
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis, NativeO3WeakQlocal.forwardGradient η i x *
        (∫ a, augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) i a x
          ∂(law D).prod (offsetLaw U))) := by
  constructor
  · exact sum_test_mul_integral_augmentedLocalDensity_sub_base D G hrange U
      (fun g => canonicalEnergyDensity U g P) (fun g => cellBaseEnergyDensity U g P)
      (fun g => canonicalEnergyCurrent U g P)
      (fun a x => (canonicalExtendedDensity_eq_base_add_divergence G U hU P s a x).1) η S hη
  · exact sum_test_mul_integral_augmentedLocalDensity_sub_base D G hrange U
      (fun g => canonicalDifferenceDensity U g P s) (fun g => cellBaseResidualDensity U g P s)
      (fun g => canonicalResidualCurrent U g P s)
      (fun a x => (canonicalExtendedDensity_eq_base_add_divergence G U hU P s a x).2) η S hη

end

end SquareIce.InfiniteVolume.NativeO3CanonicalCrossMoments
