import SquareIce.InfiniteVolume.Basic

/-! Measurability from finite cylinders of the normalized height. -/

open scoped BigOperators
open MeasureTheory
open Classical

namespace SquareIce
namespace ComponentBandBridge

open InfiniteVolume

noncomputable section

/-- Measurability of a signed finite integer sum with variable summands. -/
lemma measurable_intSum_apply (f : ℤ → Environment → ℤ)
    (hf : ∀ k, Measurable (f k)) (n : ℤ) :
    Measurable (fun ω => intSum (fun k => f k ω) n) := by
  cases n with
  | ofNat n =>
      simp only [intSum_ofNat]
      exact Finset.measurable_sum _ (fun k _ => hf k)
  | negSucc n =>
      simp only [intSum_negSucc]
      exact (Finset.measurable_sum (Finset.range (n + 1))
        (fun k _ => hf (-(k + 1 : ℤ)))).neg

/-- Every normalized-height coordinate is an arrow-cylinder observable. -/
lemma measurable_normalizedHeight (x : Lattice) :
    Measurable (fun ω : Environment => normalizedHeight ω x) := by
  unfold normalizedHeight potential
  apply Measurable.add
  · apply measurable_intSum_apply
    intro j
    exact measurable_arrow 0 ((0, j) + (0, 1))
  · apply measurable_intSum_apply
    intro i
    exact (measurable_arrow 1 ((i, x.2) + (1, 0))).neg

/-- A finite cylinder specified by all normalized heights on a finite face set. -/
def heightCylinder (s : Finset Lattice) (a : (↥s → ℤ)) : Set Environment :=
  {ω | ∀ x (hx : x ∈ s), normalizedHeight ω x = a ⟨x, hx⟩}

lemma measurableSet_heightCylinder (s : Finset Lattice) (a : (↥s → ℤ)) :
    MeasurableSet (heightCylinder s a) := by
  rw [show heightCylinder s a = ⋂ x, ⋂ (_ : x ∈ s),
      {ω : Environment | normalizedHeight ω x = a ⟨x, ‹_›⟩} by
    ext ω
    simp only [heightCylinder, Set.mem_ofPred_eq, Set.mem_iInter]]
  exact MeasurableSet.iInter (fun x => MeasurableSet.iInter (fun hx =>
    measurableSet_eq_fun (measurable_normalizedHeight x) measurable_const))

/-- Positive persistence of a proposition on a finite normalized-height cylinder. -/
def HeightLocallyPersistent (P : Environment → Prop) : Prop :=
  ∀ ω, P ω → ∃ s : Finset Lattice, ∀ η,
    (∀ x ∈ s, normalizedHeight η x = normalizedHeight ω x) → P η

/-- Height-cylinder predicates form an open, hence measurable, family.
The union is over finite patterns, not over environments. -/
theorem measurableSet_of_heightLocallyPersistent {P : Environment → Prop}
    (hP : HeightLocallyPersistent P) : MeasurableSet {ω | P ω} := by
  let A : Set Environment := {ω | P ω}
  have hrepr : A = ⋃ s : Finset Lattice, ⋃ a : (↥s → ℤ),
      ⋃ (_ : heightCylinder s a ⊆ A), heightCylinder s a := by
    ext ω
    constructor
    · intro hω
      obtain ⟨s, hs⟩ := hP ω hω
      let a : (↥s → ℤ) := fun x => normalizedHeight ω x
      have hωa : ω ∈ heightCylinder s a := by
        intro x hx
        rfl
      have hsub : heightCylinder s a ⊆ A := by
        intro η hη
        apply hs η
        intro x hx
        exact hη x hx
      apply Set.mem_iUnion.mpr
      refine ⟨s, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨hsub, hωa⟩⟩⟩
    · intro hω
      obtain ⟨s, hω⟩ := Set.mem_iUnion.mp hω
      obtain ⟨a, hω⟩ := Set.mem_iUnion.mp hω
      obtain ⟨hsub, hω⟩ := Set.mem_iUnion.mp hω
      exact hsub hω
  change MeasurableSet A
  rw [hrepr]
  exact MeasurableSet.iUnion (fun s => MeasurableSet.iUnion (fun a =>
    MeasurableSet.iUnion (fun _ => measurableSet_heightCylinder s a)))

/-- Exact finite-height persistence gives measurability into a countable type. -/
theorem measurable_of_heightPersistent {β : Type*} [Countable β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : Environment → β}
    (hf : ∀ ω, ∃ s : Finset Lattice, ∀ η,
      (∀ x ∈ s, normalizedHeight η x = normalizedHeight ω x) → f η = f ω) :
    Measurable f := by
  apply measurable_to_countable
  intro ω
  exact measurableSet_of_heightLocallyPersistent (fun ξ hξ => by
    obtain ⟨s, hs⟩ := hf ξ
    exact ⟨s, fun η hη => (hs η hη).trans hξ⟩)

end
end ComponentBandBridge
end SquareIce
