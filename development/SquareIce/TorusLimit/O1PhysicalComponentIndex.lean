import SquareIce.Components.ExternalBoundaryNesting
import SquareIce.TorusLimit.ActualComponentPotentialValues
import SquareIce.TorusLimit.HeightVariance
import SquareIce.TorusLimit.CanonicalActualExternalBoundaries

/-!
Source-reviewed candidate, NOT yet elaborated with Lean.
Base: bc0dfbf1d2df29e819774c4d5fb53a78b61bf43d.
The existing seed-indexed nesting premise cannot hold on a law with
positive diagonal height second moment. The replacement below indexes
geometry by physical bounded components. It does not assume or prove
nesting for the replacement geometry.
-/

open scoped ENNReal
open Set Filter MeasureTheory Classical

namespace SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit

noncomputable section

variable {D : StationaryModel} {ι : Type*} {B : AEActualBandData D ι}

/-- The old nesting premise separates even two marks of the same component. -/
theorem index_eq_of_same_component_of_DKKLMInput
    (X : ActualExternalBoundaries (B := B)) {ω : Environment}
    (hf : B.AllFiniteAt ω) (N : Components.DKKLMInput (X.geometry hf))
    {i j : ι}
    (hcomp : complementComponent (normalizedHeight ω) (B.seed j) =
      complementComponent (normalizedHeight ω) (B.seed i)) : i = j := by
  let G := X.geometry hf
  have hp : G.potential i (B.seed i) = G.potential j (B.seed i) :=
    componentPotential_eq_of_complementComponent_eq hcomp (hf i) (hf j) _
  have hi : G.Active i (B.seed i) := by
    change componentPotential (normalizedHeight ω) (B.seed i) (hf i) (B.seed i) ≠ 0
    rcases componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω)
      (B.oddSeed i) (hf i) with h | h <;> rw [h] <;> norm_num
  have hj : G.Active j (B.seed i) := by
    change G.potential j (B.seed i) ≠ 0
    rw [← hp]
    exact hi
  have hfill : G.fill i = G.fill j := by
    change planeFill (normalizedHeight ω) (B.seed i) (hf i) =
      planeFill (normalizedHeight ω) (B.seed j) (hf j)
    unfold planeFill
    rw [dualFill_eq_of_complementComponent_eq hcomp (hf i) (hf j)]
  rcases N.nested (B.seed i) hi hj with heq | hlt | hgt
  · exact heq
  · have hs := N.fill_ssubset hi hj hlt
    change G.fill i ⊂ G.fill j at hs
    exact (hs.2 (by simpa only [hfill] using (Set.Subset.rfl : G.fill j ⊆ G.fill j))).elim
  · have hs := N.fill_ssubset hj hi hgt
    change G.fill j ⊂ G.fill i at hs
    exact (hs.2 (by simpa only [hfill] using (Set.Subset.rfl : G.fill j ⊆ G.fill j))).elim

/-- Completeness of the marks makes the old premise force singleton components. -/
theorem member_eq_seed_of_DKKLMInput
    (X : ActualExternalBoundaries (B := B)) {ω : Environment}
    (hf : B.AllFiniteAt ω) (N : Components.DKKLMInput (X.geometry hf))
    {v w : Lattice} (hv : OddFace v)
    (hw : w ∈ complementComponent (normalizedHeight ω) v) : w = v := by
  obtain ⟨i, hi⟩ := X.seed_complete v hv
  obtain ⟨j, hj⟩ := X.seed_complete w (oddFace_of_mem_complementComponent hv hw)
  have hcomp : complementComponent (normalizedHeight ω) (B.seed j) =
      complementComponent (normalizedHeight ω) (B.seed i) := by
    rw [hi, hj]
    ext z
    exact ⟨fun hz => Relation.EqvGen.trans _ _ _ hw hz,
      fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hw) hz⟩
  have heq := index_eq_of_same_component_of_DKKLMInput X hf N hcomp
  exact hj.symm.trans ((congrArg B.seed heq.symm).trans hi)

/-- Singleton odd components imply zero normalized height at (1,1). -/
theorem diagonalHeight_zero_of_DKKLMInput
    (X : ActualExternalBoundaries (B := B)) {ω : Environment}
    (hf : B.AllFiniteAt ω) (N : Components.DKKLMInput (X.geometry hf)) :
    normalizedHeight ω (1, 1) = 0 := by
  let h := normalizedHeight ω
  have hu : EvenFace (0 : Lattice) := ⟨0, by decide⟩
  have hz : EvenFace ((1, 1) : Lattice) := ⟨1, by decide⟩
  have hv : OddFace ((1, 0) : Lattice) := ⟨0, by decide⟩
  have huv : Adjacent (0 : Lattice) (1, 0) := by unfold Adjacent; decide
  have huw : Adjacent (0 : Lattice) (0, 1) := by unfold Adjacent; decide
  have hzv : Adjacent ((1, 1) : Lattice) (1, 0) := by unfold Adjacent; decide
  have hzw : Adjacent ((1, 1) : Lattice) (0, 1) := by unfold Adjacent; decide
  have hs : evenSpin h 0 = evenSpin h (1, 1) := by
    by_contra hne
    have hstep : OddOpenStep h (1, 0) (0, 1) :=
      ⟨by unfold DiagonalAdjacent; decide, hv, 0, (1, 1), hu, hz, huv, huw, hzv, hzw, hne⟩
    have heq := member_eq_seed_of_DKKLMInput X hf N hv (oddOpenStep_connected hstep)
    exact (by decide : ((0, 1) : Lattice) ≠ (1, 0)) heq
  have h1 := spin_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω) huv hu
  have h2 := spin_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω) hzv hz
  change h (1, 0) - h 0 = evenSpin h 0 * oddSpin h (1, 0) at h1
  change h (1, 0) - h (1, 1) = evenSpin h (1, 1) * oddSpin h (1, 0) at h2
  rw [hs] at h1
  have h0 : h 0 = 0 := normalizedHeight_zero ω
  change h (1, 1) = 0
  linarith

/-- The old full-plane premise forces zero diagonal height almost surely. -/
theorem ae_diagonalHeight_zero_of_DKKLMFullPlaneInterface
    (X : ActualExternalBoundaries (B := B)) (hX : DKKLMFullPlaneInterface X) :
    ∀ᵐ ω ∂D.π, normalizedHeight ω (1, 1) = 0 := by
  filter_upwards [B.ae_allFiniteAt, hX] with ω hf hN
  exact diagonalHeight_zero_of_DKKLMInput X hf (hN hf)

/-- Incompatibility with any strictly positive diagonal height second moment. -/
theorem not_DKKLMFullPlaneInterface_of_positive_diagonalMoment
    (X : ActualExternalBoundaries (B := B))
    (hpos : 0 < heightSecondMoment D.π (0 : Lattice) (1, 1)) :
    ¬ DKKLMFullPlaneInterface X := by
  intro hX
  have hz : heightSecondMoment D.π (0 : Lattice) (1, 1) = 0 := by
    unfold heightSecondMoment
    calc
      _ = ∫ ω, (0 : ℝ) ∂D.π := by
        apply integral_congr_ae
        filter_upwards [ae_diagonalHeight_zero_of_DKKLMFullPlaneInterface X hX] with ω hω
        simp [heightSecondFunction, heightDifferenceFunction, hω, normalizedHeight_zero]
      _ = 0 := by simp
  rw [hz] at hpos
  exact (lt_irrefl 0) hpos

/-- The map from odd-face marks to the existing physical component type. -/
def physicalComponentOfIndex {ω : Environment} (hf : B.AllFiniteAt ω) (i : ι) :
    BoundedOddComponent (normalizedHeight ω) :=
  BoundedOddComponent.ofSeed (B.seed i) (B.oddSeed i) (hf i)

/-- Choose an existing mark of the representative of a physical component. -/
noncomputable def physicalComponentIndex (X : ActualExternalBoundaries (B := B))
    {ω : Environment} (C : BoundedOddComponent (normalizedHeight ω)) : ι :=
  Classical.choose (X.seed_complete C.representative C.2.2.choose_spec.1)

@[simp] theorem seed_physicalComponentIndex (X : ActualExternalBoundaries (B := B))
    {ω : Environment} (C : BoundedOddComponent (normalizedHeight ω)) :
    B.seed (physicalComponentIndex X C) = C.representative :=
  Classical.choose_spec (X.seed_complete C.representative C.2.2.choose_spec.1)

/-- No component is lost by passing to physical indices. -/
theorem physicalComponentOfIndex_rightInverse
    (X : ActualExternalBoundaries (B := B)) {ω : Environment} (hf : B.AllFiniteAt ω)
    (C : BoundedOddComponent (normalizedHeight ω)) :
    physicalComponentOfIndex hf (physicalComponentIndex X C) = C := by
  apply Subtype.ext
  change complementComponent (normalizedHeight ω) (B.seed (physicalComponentIndex X C)) = C.1
  rw [seed_physicalComponentIndex, C.complementComponent_representative]

/-- Pointwise physical-component geometry, retaining actual exterior data.
The full-plane nesting and measurability theorems for this geometry still
need to be proved. -/
noncomputable def physicalComponentGeometry
    (X : ActualExternalBoundaries (B := B)) {ω : Environment} (hf : B.AllFiniteAt ω) :
    Components.Geometry (BoundedOddComponent (normalizedHeight ω)) (ℝ × ℝ) Lattice where
  toAmbient := Components.integerToPlane
  potential C := (X.geometry hf).potential (physicalComponentIndex X C)
  fill C := (X.geometry hf).fill (physicalComponentIndex X C)
  interior C := X.interior ω (physicalComponentIndex X C)
  boundarySign C := X.boundarySign ω (physicalComponentIndex X C)
  boundarySign_values C := X.boundarySign_values ω (physicalComponentIndex X C)
  fill_bounded C := (X.geometry hf).fill_bounded (physicalComponentIndex X C)

/-- The physical geometry uses exactly the original potential at every mark,
not just at a selected representative. -/
theorem physicalComponentGeometry_potential_ofIndex
    (X : ActualExternalBoundaries (B := B)) {ω : Environment} (hf : B.AllFiniteAt ω)
    (i : ι) (x : Lattice) :
    (physicalComponentGeometry X hf).potential (physicalComponentOfIndex hf i) x =
      (X.geometry hf).potential i x := by
  let j := physicalComponentIndex X (physicalComponentOfIndex hf i)
  have heq := physicalComponentOfIndex_rightInverse X hf (physicalComponentOfIndex hf i)
  have hcomp := congrArg Subtype.val heq
  change complementComponent (normalizedHeight ω) (B.seed j) =
    complementComponent (normalizedHeight ω) (B.seed i) at hcomp
  exact componentPotential_eq_of_complementComponent_eq hcomp.symm (hf j) (hf i) x

/-- Physical reindexing also preserves the filled region. -/
theorem physicalComponentGeometry_fill_ofIndex
    (X : ActualExternalBoundaries (B := B)) {ω : Environment} (hf : B.AllFiniteAt ω)
    (i : ι) :
    (physicalComponentGeometry X hf).fill (physicalComponentOfIndex hf i) =
      (X.geometry hf).fill i := by
  let j := physicalComponentIndex X (physicalComponentOfIndex hf i)
  have heq := physicalComponentOfIndex_rightInverse X hf (physicalComponentOfIndex hf i)
  have hcomp := congrArg Subtype.val heq
  change complementComponent (normalizedHeight ω) (B.seed j) =
    complementComponent (normalizedHeight ω) (B.seed i) at hcomp
  change planeFill (normalizedHeight ω) (B.seed j) (hf j) =
    planeFill (normalizedHeight ω) (B.seed i) (hf i)
  unfold planeFill
  rw [dualFill_eq_of_complementComponent_eq hcomp.symm (hf j) (hf i)]

/-- Replacement E4 proposition: strict nesting is asserted only for
actual distinct physical components. This proposition is not proved here. -/
def PhysicalDKKLMFullPlaneInterface
    (X : ActualExternalBoundaries (B := B)) : Prop :=
  ∀ᵐ ω ∂D.π, ∀ hf : B.AllFiniteAt ω,
    Components.DKKLMInput (physicalComponentGeometry X hf)

end
end SquareIce.ComponentBandBridge.AEActualBandData
