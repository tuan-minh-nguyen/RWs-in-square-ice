/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Crossings.ExactCrossingSourceTransfer
import SquareIce.Components.Moments.PhysicalCountMoments
import SquareIce.Components.Crossings.SaturatedPhysicalBandClient

set_option warningAsError true

/-!
# Common-plane realization of the physical same-scale crossing interface

The physical component index removes duplicate marks before the geometry is
constructed.  On the common almost-sure finite-component event, the native
Jordan nesting and finite-path sign-alternation theorems therefore apply to
the complete saturated band.  We extract an ordered alternating crossing
family of cardinality exactly `sourceSameScaleCount` at every root and every
real scale.  The empty band is handled separately.

No ordered-path or `ActualSameScaleCrossingInterface` premise is used.  The
cited DKKLM source probability laws remain inputs through `SourceInput`, and
almost-sure finiteness of every odd component remains a separate input.
-/

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane

noncomputable section

/-- On one common probability-one event, every root and every real scale has
an ordered family on the actual four manuscript rectangles, with alternating
physical signs and length exactly the duplicate-free source count. -/
theorem ae_exact_orderedCrossingFamily
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t) := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_all_iff.mpr hfinite
  filter_upwards [hall, ae_exists_physicalGeometry_dkklm D hfinite]
    with ω hfin hgeometry
  obtain ⟨E, N, _hplanar⟩ := hgeometry
  intro x t ht
  let B := AEActualBandData.saturated D t hfinite
  have hf : B.AllFiniteAt ω := hfin
  have hs := AEActualBandData.saturated_isSeedSaturated D t hfinite
  by_cases hpos : 0 < sourceSameScaleCount (normalizedHeight ω) x t
  · have hactive :=
      (sourceSameScaleCount_pos_iff_exists_isActiveAt B hs hf x).mp hpos
    exact (exists_orderedCrossings_of_saturated_isActiveAt B hs hf E N x ht hactive).2
  · have hzero : sourceSameScaleCount (normalizedHeight ω) x t = 0 := by omega
    refine ⟨0, 1, Or.inl rfl, ?_⟩
    rw [hzero]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- The exact families give the manuscript's `N_t ≤ 2 + Z_d ≤ 2 + ΣZ`
comparison simultaneously at all roots and real scales on one AE event. -/
theorem ae_sourceSameScaleCount_le_sum_actualOrderedCrossingZ
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
      sourceSameScaleCount (normalizedHeight ω) x t ≤
        2 + ∑ d, actualOrderedCrossingZ ω x t d := by
  filter_upwards [ae_exact_orderedCrossingFamily D hfinite] with ω hω
  intro x t ht
  exact sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ ω x t
    (hω x t ht)

/-- Transport only the counter name, retaining the same common AE event and
all four actual rectangle counters. -/
theorem ae_sourceSameScaleCount_le_sum_of_Z_eq
    (D : StationaryModel)
    (A : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
      sourceSameScaleCount (normalizedHeight ω) x t ≤
        2 + ∑ d, A.Z ω x t d := by
  filter_upwards [ae_sourceSameScaleCount_le_sum_actualOrderedCrossingZ D hfinite]
    with ω hω
  intro x t ht
  calc
    sourceSameScaleCount (normalizedHeight ω) x t ≤
        2 + ∑ d, actualOrderedCrossingZ ω x t d := hω x t ht
    _ = 2 + ∑ d, A.Z ω x t d := by
      apply congrArg (2 + ·)
      apply Finset.sum_congr rfl
      intro d _hd
      exact (hZ ω x t d).symm

/-- The existing fixed-`(x,t)` AE interface is realized from the stronger
simultaneous common-plane statement. -/
theorem aeInterface_of_Z_eq
    (D : StationaryModel)
    (A : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    O1AECount.AEInterface D A := by
  intro x t ht
  filter_upwards [ae_sourceSameScaleCount_le_sum_of_Z_eq D A hZ hfinite]
    with ω hω
  exact hω x t ht

namespace UnpinnedSource

open SquareIce.UnpinnedDKKLM

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The accepted exact `c = 1` source carrier needs no additional ordered-path
or same-scale crossing premise: physical Jordan geometry supplies it AE. -/
theorem aeInterface
    {D : StationaryModel} {μ : Measure Ω} {arrows : Ω → Environment}
    {height : Ω → Lattice → ℤ} (S : SourceInput D μ arrows height)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    O1AECount.AEInterface D (toCrossingArmTails S) :=
  aeInterface_of_Z_eq D (toCrossingArmTails S) (fun _ _ _ _ => rfl) hfinite

end UnpinnedSource

end
end SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane
