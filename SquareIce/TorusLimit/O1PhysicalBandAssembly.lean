import SquareIce.TorusLimit.O1PhysicalNestingAlternation
import SquareIce.Components.ActualSameScaleCrossingBridge

/-!
Source draft, with elaboration checked at fffeaee8.  This is the one-copy finite physical band and
its actual source-count identification. The existing seed-normalized
observables remain unchanged; only the strict ordering geometry is replaced.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Set Classical Filter MeasureTheory ProbabilityTheory
open SquareIce SquareIce.InfiniteVolume SquareIce.Components SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.TorusLimit.O1PhysicalNesting

namespace SquareIce.ComponentBandBridge.AEActualBandData

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
variable {ω : Environment} (hf : B.AllFiniteAt ω)

/-- A finite physical index set, not a finite set of marks. -/
def physicalBand (x : Lattice) : Finset (Comp (normalizedHeight ω)) :=
  (B.components x ω).image (fun i => BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i))

lemma physicalBand_mem_iff (hcomplete : B.SeedComplete)
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (x : Lattice) (C : Comp (normalizedHeight ω)) :
    C ∈ physicalBand B hf x ↔
      (physicalGeometry E).Active C x ∧ B.scale < (physicalGeometry E).radius C ∧
        (physicalGeometry E).radius C ≤ 2 * B.scale := by
  have value_at_seed (i : ι) (z : Lattice) :
      (physicalGeometry E).potential (BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i)) z =
      componentPotential (normalizedHeight ω) (B.seed i) (hf i) z :=
    BoundedOddComponent.potential_ofSeed (B.seed i) (B.oddSeed i) (hf i) z
  have radius_at_seed (i : ι) :
      (physicalGeometry E).radius (BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i)) =
      dualRadius (normalizedHeight ω) (B.seed i) (hf i) := by
    unfold Components.Geometry.radius dualRadius planeFill
    change 1 + Metric.diam (integerToPlane '' (BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i)).fill) = _
    exact congrArg (fun S : Set Lattice => 1 + Metric.diam (integerToPlane '' S))
      (BoundedOddComponent.fill_ofSeed (B.seed i) (B.oddSeed i) (hf i))
  constructor
  · intro hC
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hf',hpot,hlow,hupp⟩ := B.mem_components.mp hi
    change (physicalGeometry E).potential (BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i)) x ≠ 0 ∧ _
    rw [value_at_seed, radius_at_seed]
    exact ⟨hpot,hlow,hupp⟩
  · rintro ⟨hpot,hlow,hupp⟩
    obtain ⟨i,hi⟩ := hcomplete C.representative C.2.2.choose_spec.1
    have heq : BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i) = C := by
      apply Subtype.ext
      change complementComponent (normalizedHeight ω) (B.seed i) = C.1
      rw [hi,C.complementComponent_representative]
    apply Finset.mem_image.mpr
    refine ⟨i, B.mem_components.mpr ⟨hf i,?_,?_,?_⟩,heq⟩
    · rw [← value_at_seed i x, heq]
      exact hpot
    · rw [← radius_at_seed i, heq]
      exact hlow
    · rw [← radius_at_seed i, heq]
      exact hupp

lemma physicalBand_card_eq_source (hcomplete : B.SeedComplete) (x : Lattice) :
    (physicalBand B hf x).card = sourceSameScaleCount (normalizedHeight ω) x B.scale := by
  rw [sourceSameScaleCount_eq_card_component_image B hcomplete x ω]
  have hset : (physicalBand B hf x).image (fun C => C.1) =
      (B.components x ω).image (fun i => complementComponent (normalizedHeight ω) (B.seed i)) := by
    unfold physicalBand
    rw [Finset.image_image]
    rfl
  rw [← hset]
  exact (Finset.card_image_of_injective (physicalBand B hf x) Subtype.val_injective).symm

lemma physicalBand_finiteActive (hcomplete : B.SeedComplete)
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C) (x : Lattice) :
    (physicalGeometry E).FiniteActiveAt (physicalBand B hf x) x := by
  intro c
  exact ((physicalBand_mem_iff B hf hcomplete E x c.1).mp c.2).1

/-- Radius monotonicity on the corrected physical geometry makes the actual
finite physical band an interval. No intermediate physical component is lost. -/
lemma physicalBand_intervalClosed (hcomplete : B.SeedComplete)
    (E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice) :
    (physicalGeometry E).IntervalClosedAt (physicalBand B hf x) x := by
  intro c d e hc hd hac had hae hce hed
  have hcr := ((physicalBand_mem_iff B hf hcomplete E x c).mp hc).2.1
  have hdr := ((physicalBand_mem_iff B hf hcomplete E x d).mp hd).2.2
  apply (physicalBand_mem_iff B hf hcomplete E x e).mpr
  exact ⟨hae, lt_of_lt_of_le hcr ((physicalGeometry E).radius_le_of_prec N hac hae hce),
    ((physicalGeometry E).radius_le_of_prec N hae had hed).trans hdr⟩

end
end SquareIce.ComponentBandBridge.AEActualBandData

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section

lemma physicalGeometry_planarSupport {h : Lattice → ℤ}
    (E : ∀ C : Comp h, NativeExteriorEnclosure C) : PlanarSupportInput (physicalGeometry E) where
  mem_fill {c x} hx := ⟨x, mem_dualFill_of_componentPotential_ne_zero
    c.finite_complementComponent_representative hx, rfl⟩
  mem_interior {c _x} hx := (E c).mem_interior_of_potential_ne_zero hx

/-- Almost-sure corrected full-plane E4. Only actual odd-component finiteness
is retained; it is not the old seed-indexed DKKLMFullPlaneInterface. -/
theorem ae_exists_physicalGeometry_dkklm (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂D.π, ∃ E : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C,
      DKKLMInput (physicalGeometry E) ∧ PlanarSupportInput (physicalGeometry E) := by
  have hall : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω := ae_all_iff.mpr hfinite
  filter_upwards [hall] with ω hω
  obtain ⟨E,hE⟩ := exists_physicalGeometry_dkklm (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) (fun v hv => hω ⟨v,hv⟩)
  exact ⟨E,hE,physicalGeometry_planarSupport E⟩

end
end SquareIce.TorusLimit.O1PhysicalNesting
