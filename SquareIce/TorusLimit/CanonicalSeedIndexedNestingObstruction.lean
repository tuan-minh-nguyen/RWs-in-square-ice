import SquareIce.TorusLimit.CanonicalActualExternalBoundaries

/-!
# Duplicate-mark obstruction for the seed-indexed nesting interface

`DKKLMInput` compares *indices*, not physical components.  On a seed-complete
family, strict fill nesting therefore forces two marks of one physical
component to be the same index.  Equivalently, the old full-plane interface
forces every odd complementary component to be a singleton almost surely.

This is an obstruction to the exposed seed-indexed premise, including its
canonical external-boundary specialization.  It is not a counterexample to
nesting after duplicate marks have been quotiented to physical components,
nor to any probability law or to O1 itself.
-/

set_option warningAsError true

open scoped ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.AEActualBandData

open Components InfiniteVolume TorusLimit

noncomputable section

variable {D : StationaryModel} {ι : Type*} {B : AEActualBandData D ι}

/-- Two active indices representing the same complementary component must be
equal: otherwise strict nesting would make one actual fill strictly contain
itself.  The seed activity uses the exact potential at its own odd seed. -/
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
    exact (hs.2 (by simpa only [hfill] using
      (Set.Subset.rfl : G.fill j ⊆ G.fill j))).elim
  · have hs := N.fill_ssubset hj hi hgt
    change G.fill j ⊂ G.fill i at hs
    exact (hs.2 (by simpa only [hfill] using
      (Set.Subset.rfl : G.fill i ⊆ G.fill i))).elim

/-- If the marks are seed-complete, the old nesting premise makes every
component of every odd face a singleton at that face. -/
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

/-- Set-valued form of the forced-singleton conclusion. -/
theorem complementComponent_eq_singleton_of_DKKLMInput
    (X : ActualExternalBoundaries (B := B)) {ω : Environment}
    (hf : B.AllFiniteAt ω) (N : Components.DKKLMInput (X.geometry hf))
    {v : Lattice} (hv : OddFace v) :
    complementComponent (normalizedHeight ω) v = {v} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  exact ⟨seed_mem_complementComponent _ _,
    fun w hw => member_eq_seed_of_DKKLMInput X hf N hv hw⟩

/-- The exposed full-plane interface forces a fixed odd component to be a
singleton almost surely. -/
theorem ae_complementComponent_eq_singleton_of_DKKLMFullPlaneInterface
    (X : ActualExternalBoundaries (B := B))
    (hX : DKKLMFullPlaneInterface X) {v : Lattice} (hv : OddFace v) :
    ∀ᵐ ω ∂D.π, complementComponent (normalizedHeight ω) v = {v} := by
  filter_upwards [B.ae_allFiniteAt, hX] with ω hf hN
  exact complementComponent_eq_singleton_of_DKKLMInput X hf (hN hf) hv

/-- A positive-measure event on which one odd component has a prescribed
second point rules out the old interface for *every* external-boundary record
on the same seed-complete band. -/
theorem not_DKKLMFullPlaneInterface_of_positive_secondPoint
    (X : ActualExternalBoundaries (B := B)) {v w : Lattice} (hv : OddFace v)
    (hw : w ≠ v) (S : Set Environment)
    (hmem : ∀ ω ∈ S, w ∈ complementComponent (normalizedHeight ω) v)
    (hpos : 0 < D.π.real S) : ¬ DKKLMFullPlaneInterface X := by
  intro hX
  have hout : ∀ᵐ ω ∂D.π, ω ∉ S := by
    filter_upwards [B.ae_allFiniteAt, hX] with ω hf hN hω
    exact hw (member_eq_seed_of_DKKLMInput X hf (hN hf) hv (hmem ω hω))
  have hzero : D.π S = 0 := by
    have hz := ae_iff.mp hout
    have hset : {a | ¬ a ∉ S} = S := by
      ext a
      simp
    rw [hset] at hz
    exact hz
  have hreal : D.π.real S = 0 := by
    simp [Measure.real_def, hzero]
  rw [hreal] at hpos
  exact (lt_irrefl 0 hpos)

end

end SquareIce.ComponentBandBridge.AEActualBandData
