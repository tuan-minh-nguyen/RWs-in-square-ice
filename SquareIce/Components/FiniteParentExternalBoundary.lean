import SquareIce.Components.NestedParentExternalBoundary
import SquareIce.Components.ActualBandMeasurability

set_option linter.style.haveILetI false

/-!
# Finite immediate parents of actual Jordan external boundaries

The parent is the next element in the innermost-to-outermost enumeration of
active interiors. `ConsecutiveAt` is therefore proved, not used as the
definition of parenthood. `NestingAlternationInput` isolates exactly the two
inputs used here; a `DKKLMInput` supplies both by projection.

The source-simple record keeps the actual seeds, finite components,
potentials, fills, signed circuits and Jordan bounded interiors together. No
full-plane E4 interface, infinite-family parent, simultaneous flip or
statistical statement is constructed.
-/

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce
namespace FiniteParentExternalBoundary

open Components ComponentBandBridge InfiniteVolume
open NestedParentExternalBoundary

noncomputable section

/-- The nesting and sign data at one selected face.  No assertion is made
at faces where a different subfamily is active. -/
structure NestingAlternationInputAt {ι A V : Type*} [PseudoMetricSpace A]
    (G : Geometry ι A V) (x : V) : Prop where
  nested : ∀ {c d : ι}, G.Active c x → G.Active d x →
    c = d ∨ G.Prec c d ∨ G.Prec d c
  sign_alternation : ∀ {c d}, G.ConsecutiveAt x c d →
    G.boundarySign d = -G.boundarySign c

/-- The full DKKLM interface supplies the local input at any selected face. -/
theorem NestingAlternationInputAt.ofDKKLM {ι A V : Type*} [PseudoMetricSpace A]
    (G : Geometry ι A V) (N : DKKLMInput G) (x : V) :
    NestingAlternationInputAt G x where
  nested := N.nested x
  sign_alternation := N.sign_alternation

/-- Interior inclusion is a linear order on the finite active family. -/
@[instance_reducible] def finiteActiveLinearOrder {ι A V : Type*} [PseudoMetricSpace A]
    (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x) :
    LinearOrder (G.ActiveComponent x) := by
  classical
  exact
    { le := fun c d => G.interior c.1 ⊆ G.interior d.1
      le_refl := fun _ => Set.Subset.rfl
      le_trans := fun _ _ _ => Set.Subset.trans
      le_antisymm := by
        intro c d hcd hdc
        apply Subtype.ext
        rcases N.nested c.2 d.2 with h | h | h
        · exact h
        · exact False.elim (h.2 hdc)
        · exact False.elim (h.2 hcd)
      le_total := by
        intro c d
        rcases N.nested c.2 d.2 with h | h | h
        · left; rw [h]
        · exact Or.inl h.1
        · exact Or.inr h.1
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _ }

/-- Innermost-to-outermost enumeration of all active entries. -/
def enumerateFiniteActive {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x) :
    letI := finiteActiveLinearOrder G x N
    Fin (Fintype.card (G.ActiveComponent x)) ≃o G.ActiveComponent x := by
  letI := finiteActiveLinearOrder G x N
  exact Fintype.orderIsoFinOfCardEq _ rfl

/-- The child at position `i` in the active interior order. -/
def finiteChildEntry {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) : ι :=
  letI := finiteActiveLinearOrder G x N
  (enumerateFiniteActive G x N ⟨i, by omega⟩).1

/-- The next, strictly larger active interior: the immediate parent. -/
def finiteParentEntry {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) : ι :=
  letI := finiteActiveLinearOrder G x N
  (enumerateFiniteActive G x N ⟨i + 1, hi⟩).1

lemma finiteChildEntry_active {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) :
    G.Active (finiteChildEntry G x N i hi) x :=
  letI := finiteActiveLinearOrder G x N
  (enumerateFiniteActive G x N ⟨i, by omega⟩).2

lemma finiteParentEntry_active {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) :
    G.Active (finiteParentEntry G x N i hi) x :=
  letI := finiteActiveLinearOrder G x N
  (enumerateFiniteActive G x N ⟨i + 1, hi⟩).2

lemma finiteChildEntry_finiteParentEntry_prec {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) :
    G.Prec (finiteChildEntry G x N i hi) (finiteParentEntry G x N i hi) := by
  letI := finiteActiveLinearOrder G x N
  exact (enumerateFiniteActive G x N).lt_iff_lt.mpr
    (show (⟨i, by omega⟩ : Fin _) < ⟨i + 1, hi⟩ by
      change i < i + 1
      omega)

/-- The enumerated parent really is consecutive in the original geometry. -/
theorem finiteChildEntry_finiteParentEntry_consecutive {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) :
    G.ConsecutiveAt x (finiteChildEntry G x N i hi) (finiteParentEntry G x N i hi) := by
  letI := finiteActiveLinearOrder G x N
  refine ⟨finiteChildEntry_active G x N i hi, finiteParentEntry_active G x N i hi,
    finiteChildEntry_finiteParentEntry_prec G x N i hi, ?_⟩
  intro e he hbetween
  let e' : G.ActiveComponent x := ⟨e, he⟩
  let k := (enumerateFiniteActive G x N).symm e'
  have hleft : enumerateFiniteActive G x N ⟨i, by omega⟩ <
      enumerateFiniteActive G x N k := by
    have hprec : G.Prec (enumerateFiniteActive G x N ⟨i, by omega⟩).1
        (enumerateFiniteActive G x N k).1 := by
      simpa only [k, e', finiteChildEntry, OrderIso.apply_symm_apply] using hbetween.1
    exact ⟨hprec.1, hprec.2⟩
  have hright : enumerateFiniteActive G x N k <
      enumerateFiniteActive G x N ⟨i + 1, hi⟩ := by
    have hprec : G.Prec (enumerateFiniteActive G x N k).1
        (enumerateFiniteActive G x N ⟨i + 1, hi⟩).1 := by
      simpa only [k, e', finiteParentEntry, OrderIso.apply_symm_apply] using hbetween.2
    exact ⟨hprec.1, hprec.2⟩
  have hik := (enumerateFiniteActive G x N).lt_iff_lt.mp hleft
  have hki := (enumerateFiniteActive G x N).lt_iff_lt.mp hright
  change i < (k : ℕ) at hik
  change (k : ℕ) < i + 1 at hki
  omega

/-- Consecutive exterior signs reverse at every parent edge. -/
theorem finiteParentEntry_sign_reversal {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)) :
    G.boundarySign (finiteParentEntry G x N i hi) =
      -G.boundarySign (finiteChildEntry G x N i hi) :=
  N.sign_alternation (finiteChildEntry_finiteParentEntry_consecutive G x N i hi)

/-- There is only one active immediate parent of the enumerated child. -/
theorem finiteParentEntry_eq_of_consecutive {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x))
    {p : ι} (hp : G.ConsecutiveAt x (finiteChildEntry G x N i hi) p) :
    finiteParentEntry G x N i hi = p := by
  letI := finiteActiveLinearOrder G x N
  let c : G.ActiveComponent x := enumerateFiniteActive G x N ⟨i, by omega⟩
  let a : G.ActiveComponent x := enumerateFiniteActive G x N ⟨i + 1, hi⟩
  let b : G.ActiveComponent x := ⟨p, hp.2.1⟩
  have hca : c < a := finiteChildEntry_finiteParentEntry_prec G x N i hi
  have hcb : c < b := hp.2.2.1
  have hcanon := finiteChildEntry_finiteParentEntry_consecutive G x N i hi
  rcases lt_trichotomy a b with hab | hab | hba
  · exact False.elim (hp.2.2.2 a.1 a.2 ⟨hca, hab⟩)
  · exact congrArg Subtype.val hab
  · exact False.elim (hcanon.2.2.2 b.1 b.2 ⟨hcb, hba⟩)

/-- The first entry has no strictly smaller active interior. -/
theorem finiteChildEntry_zero_eq_of_minimal {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (hi : 0 + 1 < Fintype.card (G.ActiveComponent x))
    {c : ι} (hc : G.Active c x)
    (hmin : ∀ e, G.Active e x → ¬G.Prec e c) :
    finiteChildEntry G x N 0 hi = c := by
  letI := finiteActiveLinearOrder G x N
  let a : G.ActiveComponent x := enumerateFiniteActive G x N ⟨0, by omega⟩
  let b : G.ActiveComponent x := ⟨c, hc⟩
  rcases lt_trichotomy a b with hab | hab | hba
  · exact False.elim (hmin a.1 a.2 hab)
  · exact congrArg Subtype.val hab
  · have hk := (enumerateFiniteActive G x N).lt_iff_lt.mp
      (show enumerateFiniteActive G x N ((enumerateFiniteActive G x N).symm b) <
        enumerateFiniteActive G x N ⟨0, by omega⟩ by simpa using hba)
    change ((enumerateFiniteActive G x N).symm b : ℕ) < 0 at hk
    exact False.elim (Nat.not_lt_zero _ hk)

/-- The child at the next position is the preceding parent. -/
lemma finiteChildEntry_succ_eq_finiteParentEntry {ι A V : Type*} [PseudoMetricSpace A]
    [Fintype ι] (G : Geometry ι A V) (x : V) (N : NestingAlternationInputAt G x)
    (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x))
    (hnext : i + 1 + 1 < Fintype.card (G.ActiveComponent x)) :
    finiteChildEntry G x N (i + 1) hnext = finiteParentEntry G x N i hi := rfl

/-- Actual components with source-simple circuits and native geometric fields. -/
structure SourceSimpleFiniteGeometry (h : Lattice → ℤ) (ι : Type*) where
  geometry : Geometry ι (ℝ × ℝ) Lattice
  seed : ι → Lattice
  finite : ∀ i, (complementComponent h (seed i)).Finite
  circuit : ι → List Lattice
  signedCircuit : ∀ i,
    SignedAgreementCircuit h (geometry.boundarySign i) (circuit i)
  potential_eq : ∀ i, geometry.potential i =
    componentPotential h (seed i) (finite i)
  fill_eq : ∀ i, geometry.fill i = planeFill h (seed i) (finite i)
  interior_eq : ∀ i, geometry.interior i =
    boundedComplementInterior (agreementCircuitPolygon (signedCircuit i))

namespace SourceSimpleFiniteGeometry

variable {h : Lattice → ℤ} {ι : Type*} (F : SourceSimpleFiniteGeometry h ι)

/-- The exterior-sign oriented primitive of one actual finite component. -/
noncomputable def potential (i : ι) : Lattice → ℤ :=
  orientedComponentPotential (F.geometry.boundarySign i) h (F.seed i) (F.finite i)

/-- Raw reconstruction in the same spin/exterior-sign orientation. -/
theorem height_sub_raw (i : ι)
    (hs : oddSpin h (F.seed i) = F.geometry.boundarySign i) (z : Lattice) :
    h z - uncenteredComponentFlip h (F.seed i) (F.finite i) z =
      2 * F.potential i z :=
  height_sub_uncenteredComponentFlip _ _ _ _ hs z

/-- Raw reconstruction in the opposite spin/exterior-sign orientation. -/
theorem raw_sub_height (i : ι)
    (hs : oddSpin h (F.seed i) = -F.geometry.boundarySign i) (z : Lattice) :
    uncenteredComponentFlip h (F.seed i) (F.finite i) z - h z =
      2 * F.potential i z :=
  uncenteredComponentFlip_sub_height _ _ _ _ hs z

/-- Origin-normalized reconstruction in the same orientation. -/
theorem height_sub_normalized (i : ι)
    (hs : oddSpin h (F.seed i) = F.geometry.boundarySign i) (z : Lattice) :
    h z - componentFlip h (F.seed i) (F.finite i) z =
      2 * (F.potential i z - F.potential i 0) :=
  height_sub_componentFlip _ _ _ _ hs z

/-- Opposite-orientation normalized identity, retaining the full gauge term. -/
theorem normalized_sub_height (i : ι)
    (hs : oddSpin h (F.seed i) = -F.geometry.boundarySign i) (z : Lattice) :
    componentFlip h (F.seed i) (F.finite i) z - h z =
      2 * (F.potential i z - F.potential i 0) := by
  simp only [componentFlip, potential, orientedComponentPotential, hs]
  ring

end SourceSimpleFiniteGeometry

/-- A fixed signed agreement circuit depends on finitely many height values. -/
theorem heightLocallyPersistent_fixedAgreementCircuit (κ : ℤ) (γ : List Lattice) :
    HeightLocallyPersistent
      (fun ω => SignedAgreementCircuit (normalizedHeight ω) κ γ) := by
  intro ω hC
  refine ⟨γ.toFinset, ?_⟩
  intro η hη
  have hheight (z : Lattice) (hz : z ∈ γ) :
      normalizedHeight η z = normalizedHeight ω z :=
    hη z (List.mem_toFinset.mpr hz)
  have hspin (z : Lattice) (hz : z ∈ γ) :
      evenSpin (normalizedHeight η) z = evenSpin (normalizedHeight ω) z := by
    simp only [evenSpin]
    rw [hheight z hz]
  rcases hC with ⟨⟨hvertices, hchain⟩, hhead, hnodup, hlength⟩
  refine ⟨⟨?_, ?_⟩, hhead, hnodup, hlength⟩
  · rw [List.forall_iff_forall_mem] at hvertices ⊢
    intro z hz
    exact ⟨(hvertices z hz).1, (hspin z hz).trans (hvertices z hz).2⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    refine ⟨huv.1, huv.2.1, ?_⟩
    exact (hspin u hu).trans (huv.2.2.trans (hspin v hv).symm)

/-- The literal fixed-circuit event is arrow-cylinder measurable. -/
theorem measurableSet_fixedAgreementCircuit (κ : ℤ) (γ : List Lattice) :
    MeasurableSet {ω : Environment |
      SignedAgreementCircuit (normalizedHeight ω) κ γ} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_fixedAgreementCircuit κ γ)

end
end FiniteParentExternalBoundary
end SquareIce
