import SquareIce.Components.ActualComponentLocality

/-!
# Measurability of the literal signed actual band

The environment sigma algebra is the arrow-cylinder sigma algebra.  This file
proves measurability from finite height-cylinder persistence of the actual
finite-component geometry.  No covariance, stationarity, probability law, or
custom measurable-space assumption is used.
-/

open scoped BigOperators
open MeasureTheory
open Classical

namespace SquareIce
namespace ComponentBandBridge

open Components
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

/-- A fixed finite-component potential is measurable in the actual environment. -/
theorem measurable_componentPotential {seed : Lattice}
    (hC : ∀ ω : Environment, (complementComponent (normalizedHeight ω) seed).Finite)
    (x : Lattice) :
    Measurable (fun ω => componentPotential (normalizedHeight ω) seed (hC ω) x) := by
  apply measurable_of_heightPersistent
  intro ω
  let R := finiteCoordinateBound (hC ω)
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  exact (componentData_eq_of_agree_on_box (hC ω) (hC η)
    (fun z hz => (hη z hz).symm) (containedInBox_finiteCoordinateBound (hC ω)) x).2.1

/-- A fixed odd-face spin is an arrow-cylinder observable. -/
lemma measurable_oddSpin_normalizedHeight (seed : Lattice) :
    Measurable (fun ω : Environment => oddSpin (normalizedHeight ω) seed) := by
  exact (measurable_of_countable (fun z : ℤ => signPow ((z - 1) / 2))).comp
    (measurable_normalizedHeight seed)

namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Activity of one fixed marked component persists on a finite height cylinder. -/
lemma heightLocallyPersistent_mem_components (x : Lattice) (i : ι) :
    HeightLocallyPersistent (fun ω => i ∈ B.components x ω) := by
  intro ω _hi
  let R := finiteCoordinateBound (B.finiteComponent ω i)
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hd := componentData_eq_of_agree_on_box (B.finiteComponent ω i)
    (B.finiteComponent η i) (fun z hz => (hη z hz).symm)
    (containedInBox_finiteCoordinateBound (B.finiteComponent ω i)) x
  change i ∈ B.components x η
  apply B.mem_components.mpr
  rw [hd.2.1, hd.2.2.2.1]
  exact B.mem_components.mp _hi

lemma measurableSet_mem_components (x : Lattice) (i : ι) :
    MeasurableSet {ω | i ∈ B.components x ω} :=
  measurableSet_of_heightLocallyPersistent (B.heightLocallyPersistent_mem_components x i)

/-- The seed preimage of an explicit finite face box.  It is finite by seed
injectivity and contains every potentially active same-scale marker. -/
noncomputable def seedBoxCandidates (x : Lattice) : Finset ι :=
  (Set.Finite.preimage B.seed_injective.injOn
    (centeredFaceBox x ⌈2 * B.scale - 1⌉₊).finite_toSet).toFinset

@[simp] lemma mem_seedBoxCandidates {x : Lattice} {i : ι} :
    i ∈ B.seedBoxCandidates x ↔
      B.seed i ∈ centeredFaceBox x ⌈2 * B.scale - 1⌉₊ := by
  simp [seedBoxCandidates]

lemma components_subset_seedBoxCandidates (x : Lattice) (ω : Environment) :
    B.components x ω ⊆ B.seedBoxCandidates x := by
  intro i hi
  apply B.mem_seedBoxCandidates.mpr
  have ha := B.mem_components.mp hi
  apply seed_mem_centeredFaceBox_of_active_of_dualRadius_le
    (B.oddSeed i) (B.finiteComponent ω i) ha.1
  have hn : 2 * B.scale - 1 ≤ (⌈2 * B.scale - 1⌉₊ : ℝ) := Nat.le_ceil _
  linarith [ha.2.2]

/-- The literal band is a sum over one fixed environment-independent finite set.
Inactive candidates contribute zero. -/
theorem value_eq_sum_seedBoxCandidates (x : Lattice) (ω : Environment) :
    B.value x ω = ∑ i ∈ B.seedBoxCandidates x,
      if i ∈ B.components x ω then
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotential (normalizedHeight ω) (B.seed i)
            (B.finiteComponent ω i) x : ℝ)
      else 0 := by
  classical
  rw [B.value_eq_sum]
  calc
    _ = ∑ i ∈ B.components x ω,
        if i ∈ B.components x ω then
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) x : ℝ)
        else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hi, if_true]
    _ = _ := by
      apply Finset.sum_subset (B.components_subset_seedBoxCandidates x ω)
      intro i _hiCand hi
      simp only [hi, if_false]

/-- Genuine measurability of the literal signed actual-band value at each face.
No finite ambient index type, covariance, stationarity, or probability premise
is required. -/
theorem measurable_value (x : Lattice) :
    Measurable (fun ω => B.value x ω) := by
  classical
  rw [show (fun ω => B.value x ω) = fun ω => ∑ i ∈ B.seedBoxCandidates x,
      if i ∈ B.components x ω then
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotential (normalizedHeight ω) (B.seed i)
            (B.finiteComponent ω i) x : ℝ)
      else 0 by
    funext ω
    exact B.value_eq_sum_seedBoxCandidates x ω]
  apply Finset.measurable_sum
  intro i _hi
  apply Measurable.ite (B.measurableSet_mem_components x i)
  · have hs : Measurable (fun ω : Environment =>
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ)) :=
      Int.cast_continuous.measurable.comp
        (measurable_oddSpin_normalizedHeight (B.seed i))
    have hp : Measurable (fun ω : Environment =>
        (componentPotential (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) x : ℝ)) :=
      Int.cast_continuous.measurable.comp
        (measurable_componentPotential (fun ω => B.finiteComponent ω i) x)
    exact hs.mul hp
  · exact measurable_const

/-- Thus the bounded-realization interface needs only its genuinely separate
covariance input.  This definition supplies neither covariance nor stationarity. -/
def toBoundedRealizationOfCovariant
    (hcov : ∀ z ω x, B.value x (translate z ω) = B.value (x + z) ω) :
    SameScaleBoundedRealization B :=
  B.toBoundedRealization (B.measurable_value) hcov

end ActualBandData

end
end ComponentBandBridge
end SquareIce
