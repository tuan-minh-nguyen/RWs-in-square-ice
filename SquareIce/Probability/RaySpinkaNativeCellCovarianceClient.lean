/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeCellCovariance
import SquareIce.Analysis.O3ActualCellCoherentSecondMoment

/-!
# Corrected coherent client for native covariance from exterior mixing

This is an actual `actualOddFiniteField` instantiation of the signed centered
normalized-cell covariance estimate.  The unit datum is the first physical
basis vector.  `CoherentE3Input` remains in scope; no legacy sign record or
independent conditional geometry is used.  The native exterior coupling and
its arrow-disagreement bound remain explicit inputs, not conclusions.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.NativeCellCovariance.Client

open SquareIce Environment InfiniteVolume TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CellGrid FiniteCell FiniteCell.Grid
open SquareIce.RaySpinka.NativeCellCovariance

noncomputable section
set_option warningAsError true

/-- Actual odd finite components, corrected coherent signs, and the first unit
physical datum.  Only the exterior coupling and geometric separation remain
statistical inputs. -/
example
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (_S : CoherentE3Input D)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (x y : Lattice)
    {Dext C : Set (Axis × Lattice)} {r : Axis × Lattice → ℝ}
    (c : NativeExteriorCoupling D Dext C r)
    (hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ q ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1),
        q ∈ Dext \ C) :
    ∃ I : Finset (Axis × Lattice),
      (∫ ω, (normalizedCumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ ν hν t (datum2Basis (Sum.inl 0)) x ω -
          ∫ η, normalizedCumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ ν hν t (datum2Basis (Sum.inl 0)) x η ∂D.π) *
        (normalizedCumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ ν hν t (datum2Basis (Sum.inl 0)) y ω -
          ∫ η, normalizedCumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ ν hν t (datum2Basis (Sum.inl 0)) y η ∂D.π) ∂D.π) ≤
        2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D
              (actualOddFiniteField D E hradius) Ncut σ U θ ν hν t
              (datum2Basis (Sum.inl 0)) x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D
              (actualOddFiniteField D E hradius) Ncut σ U θ ν hν t
              (datum2Basis (Sum.inl 0)) y ω ^ 4 ∂D.π)) *
          Real.sqrt (∑ q ∈ I, r q) := by
  exact exists_normalizedCumulativeCell_signedCovariance_le_of_nativeExteriorCoupling
    D (actualOddFiniteField D E hradius) Ncut σ U θ ν hν t
      (datum2Basis (Sum.inl 0)) x y c hsep

end
end SquareIce.RaySpinka.NativeCellCovariance.Client
