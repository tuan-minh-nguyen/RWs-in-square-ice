import SquareIce.InfiniteVolume.NativeO3AdjointExtension

/-!
# Weak full-lattice `qlocal` identities

The pointwise full-lattice adjoint identity is paired with an arbitrary test
whose nonzero values are contained in a finite set `S`.  The explicit stencil
also contains both predecessor translates of `S`.  Thus every sum below is a
finite sum, and no decay or summability assumption on the current is needed.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3WeakQlocal

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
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
open SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence
open SquareIce.InfiniteVolume.NativeO3AdjointExtension
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The forward lattice gradient used with counting measure. -/
def forwardGradient (η : Lattice → ℝ) (i : Axis) (x : Lattice) : ℝ :=
  η (x + step i) - η x

/-- The finite stencil on which the weak lattice adjoint identity is proved.
The two predecessor translates are exactly what is needed to reindex the two
backward-divergence terms without discarding a boundary term. -/
def divergenceTestStencil (S : Finset Lattice) : Finset Lattice :=
  S ∪ S.image (fun x => x - step 0) ∪ S.image (fun x => x - step 1)

/-- Finite summation by parts in one coordinate.  `S` contains the support of
`η`; `T` contains `S` and its predecessor translate. -/
theorem sum_mul_backwardDifference_eq_forwardGradient
    (η : Lattice → ℝ) (V : Lattice → ℝ) (i : Axis) (S T : Finset Lattice)
    (hη : ∀ x, η x ≠ 0 → x ∈ S) (hST : S ⊆ T)
    (hpre : S.image (fun x => x - step i) ⊆ T) :
    (∑ x ∈ T, η x * (V (x - step i) - V x)) =
      ∑ x ∈ T, forwardGradient η i x * V x := by
  classical
  have hback : (∑ x ∈ T, η x * V (x - step i)) =
      ∑ x ∈ S, η x * V (x - step i) := by
    symm
    apply Finset.sum_subset hST
    intro x _ hxS
    by_cases hx : η x = 0
    · simp [hx]
    · exact (hxS (hη x hx)).elim
  have hshift : (∑ y ∈ T, η (y + step i) * V y) =
      ∑ y ∈ S.image (fun x => x - step i), η (y + step i) * V y := by
    symm
    apply Finset.sum_subset hpre
    intro y _ hy
    by_cases hy0 : η (y + step i) = 0
    · simp [hy0]
    · exfalso
      apply hy
      apply Finset.mem_image.mpr
      refine ⟨y + step i, hη _ hy0, ?_⟩
      abel
  have himage : (∑ y ∈ S.image (fun x => x - step i), η (y + step i) * V y) =
      ∑ x ∈ S, η x * V (x - step i) := by
    rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)]
    simp
  have hmain : (∑ x ∈ T, η x * V (x - step i)) =
      ∑ y ∈ T, η (y + step i) * V y := by
    rw [hback, hshift, himage]
  calc
    (∑ x ∈ T, η x * (V (x - step i) - V x)) =
        (∑ x ∈ T, η x * V (x - step i)) - ∑ x ∈ T, η x * V x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (∑ y ∈ T, η (y + step i) * V y) - ∑ x ∈ T, η x * V x := by rw [hmain]
    _ = ∑ x ∈ T, forwardGradient η i x * V x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      unfold forwardGradient
      ring

/-- The exact counting-measure adjoint identity for the backward divergence,
with every boundary contribution retained on the explicit stencil. -/
theorem sum_mul_divergence_eq_forwardGradient
    (η : Lattice → ℝ) (V : Axis → Lattice → ℝ) (S : Finset Lattice)
    (hη : ∀ x, η x ≠ 0 → x ∈ S) :
    (∑ x ∈ divergenceTestStencil S,
      η x * MinimizerDivergence.currentDivergenceData V x) =
    ∑ x ∈ divergenceTestStencil S, ∑ i : Axis,
      forwardGradient η i x * V i x := by
  let T := divergenceTestStencil S
  have hST : S ⊆ T := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hp (i : Axis) : S.image (fun x => x - step i) ⊆ T := by
    fin_cases i
    · intro x hx
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    · intro x hx
      exact Finset.mem_union_right _ hx
  simp only [MinimizerDivergence.currentDivergenceData, Fin.sum_univ_two]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [sum_mul_backwardDifference_eq_forwardGradient η (V 0) 0 S T hη hST (hp 0),
    sum_mul_backwardDifference_eq_forwardGradient η (V 1) 1 S T hη hST (hp 1)]

/-- Weak form of any pointwise extended density/base/divergence identity. -/
theorem augmentedLocalDensity_weak
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (d b : (Face U → ℝ) → Vertex U → ℝ) (V : (Face U → ℝ) → EdgeField U)
    (h : ∀ (a : Ω × GridOffset U) (x : Lattice),
      augmentedLocalVertexValue G U d a x =
        augmentedLocalVertexValue G U b a x +
        MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x)
    (a : Ω × GridOffset U) (η : Lattice → ℝ) (S : Finset Lattice)
    (hη : ∀ x, η x ≠ 0 → x ∈ S) :
    (∑ x ∈ divergenceTestStencil S, η x * augmentedLocalVertexValue G U d a x) =
      (∑ x ∈ divergenceTestStencil S, η x * augmentedLocalVertexValue G U b a x) +
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis,
        forwardGradient η i x * augmentedLocalEdgeValue G U V i a x := by
  calc
    _ = ∑ x ∈ divergenceTestStencil S, η x *
        (augmentedLocalVertexValue G U b a x +
        MinimizerDivergence.currentDivergenceData
          (fun i y => augmentedLocalEdgeValue G U V i a y) x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [h a x]
    _ = (∑ x ∈ divergenceTestStencil S, η x * augmentedLocalVertexValue G U b a x) +
        ∑ x ∈ divergenceTestStencil S, η x *
          MinimizerDivergence.currentDivergenceData
            (fun i y => augmentedLocalEdgeValue G U V i a y) x := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [sum_mul_divergence_eq_forwardGradient η _ S hη]

/-- Both normalized `qdens` identities as exact weak full-lattice identities.
The same canonical minimizer, residual potential and physical currents as in
the finite-cell formula are used; the second current retains its factor `s⁻¹`. -/
theorem canonicalExtendedDensity_weak
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (hU : U.m = U.n)
    (P : Datum2) (s : ℝ) (a : Ω × GridOffset U)
    (η : Lattice → ℝ) (S : Finset Lattice) (hη : ∀ x, η x ≠ 0 → x ∈ S) :
    ((∑ x ∈ divergenceTestStencil S,
        η x * augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P) a x) =
      (∑ x ∈ divergenceTestStencil S,
        η x * augmentedLocalVertexValue G U (fun g => cellBaseEnergyDensity U g P) a x) +
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis,
        forwardGradient η i x *
          augmentedLocalEdgeValue G U (fun g => canonicalEnergyCurrent U g P) i a x) ∧
    ((∑ x ∈ divergenceTestStencil S,
        η x * augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x) =
      (∑ x ∈ divergenceTestStencil S,
        η x * augmentedLocalVertexValue G U (fun g => cellBaseResidualDensity U g P s) a x) +
      ∑ x ∈ divergenceTestStencil S, ∑ i : Axis,
        forwardGradient η i x *
          augmentedLocalEdgeValue G U (fun g => canonicalResidualCurrent U g P s) i a x) := by
  constructor
  · apply augmentedLocalDensity_weak G U _ _ _ _ a η S hη
    intro a x
    exact (canonicalExtendedDensity_eq_base_add_divergence G U hU P s a x).1
  · apply augmentedLocalDensity_weak G U _ _ _ _ a η S hη
    intro a x
    exact (canonicalExtendedDensity_eq_base_add_divergence G U hU P s a x).2

end
end SquareIce.InfiniteVolume.NativeO3WeakQlocal
