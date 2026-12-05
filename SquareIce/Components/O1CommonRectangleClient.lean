import SquareIce.Components.O1CommonRectangle

set_option warningAsError true

/-!
# Saturated-band client for the actual common rectangle

The new results in this file apply the common-rectangle construction to the
one-copy physical component family of `AEActualBandData`.  The second theorem
keeps the entire saturated odd-face family on one almost-everywhere finite
component event.  Nonemptiness of the same-scale band is an explicit
hypothesis; no positive probability or crossing-count estimate is asserted.
-/

open scoped BigOperators ENNReal
open Set Classical MeasureTheory Filter
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.OrderedRectangleCrossings

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section

/-- The physical image of a seed-complete actual band has one shared exact
manuscript rectangle direction.  Unlike the general finite-family theorem,
this statement is phrased entirely using the band's own finiteness proof,
seed-completeness field, scale and physical component image. -/
theorem physicalBand_common_rectangle
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {ω : Environment} (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice)
    (ht : 32 ≤ B.scale) (hne : (B.physicalBand hf x).Nonempty) :
    ∃ d : Fin 4, ∀ C ∈ B.physicalBand hf x,
      (∃ a ∈ (E C).walk.support,
        crossingProgress d (a - x) ≤ crossingStart (crossingN B.scale) d) ∧
      (∃ a ∈ (E C).walk.support,
        crossingStart (crossingN B.scale) d + (crossingN B.scale : ℤ) ≤
          crossingProgress d (a - x)) ∧
      (∀ a ∈ (E C).walk.support,
        -(24 * (crossingN B.scale : ℤ)) ≤ crossingOrder d (a - x) ∧
          crossingOrder d (a - x) ≤ 24 * (crossingN B.scale : ℤ)) := by
  apply physical_common_rectangle E N x ht (B.physicalBand hf x) hne
    (B.physicalBand_finiteActive hf hcomplete E x)
  intro C hC
  exact ((B.physicalBand_mem_iff hf hcomplete E x C).mp hC).2

/-- On one AE event, every proof of finiteness for the saturated odd-face
family gives the same physical band and a common rectangle direction for all
of its components.  The returned circuits are exhaustive native exterior
circuits of the actual signed normalized-height components. -/
theorem ae_saturated_physicalBand_common_rectangle
    (D : StationaryModel) (scale : ℝ)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (x : Lattice) (ht : 32 ≤ scale)
    (hne : ∀ᵐ ω ∂D.π, ∀ hf : (AEActualBandData.saturated D scale hfinite).AllFiniteAt ω,
      ((AEActualBandData.saturated D scale hfinite).physicalBand hf x).Nonempty) :
    ∀ᵐ ω ∂D.π, ∀ hf : (AEActualBandData.saturated D scale hfinite).AllFiniteAt ω,
      ∃ (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
        (d : Fin 4), ∀ C ∈ (AEActualBandData.saturated D scale hfinite).physicalBand hf x,
        (∃ a ∈ (E C).walk.support,
          crossingProgress d (a - x) ≤ crossingStart (crossingN scale) d) ∧
        (∃ a ∈ (E C).walk.support,
          crossingStart (crossingN scale) d + (crossingN scale : ℤ) ≤
            crossingProgress d (a - x)) ∧
        (∀ a ∈ (E C).walk.support,
          -(24 * (crossingN scale : ℤ)) ≤ crossingOrder d (a - x) ∧
            crossingOrder d (a - x) ≤ 24 * (crossingN scale : ℤ)) := by
  let B := AEActualBandData.saturated D scale hfinite
  have hcomplete : B.SeedComplete :=
    B.seedComplete_of_isSeedSaturated (AEActualBandData.saturated_isSeedSaturated D scale hfinite)
  filter_upwards [B.ae_allFiniteAt, ae_exists_physicalGeometry_dkklm D hfinite, hne]
    with ω hf hgeometry hband
  intro hf'
  have hproof : hf' = hf := Subsingleton.elim _ _
  subst hf'
  obtain ⟨E, N, -⟩ := hgeometry
  obtain ⟨d, hd⟩ := physicalBand_common_rectangle B hf hcomplete E N x ht (hband hf)
  exact ⟨E, d, hd⟩

end
end SquareIce.TorusLimit.O1PhysicalNesting
