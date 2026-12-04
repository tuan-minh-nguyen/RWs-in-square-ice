import SquareIce.TorusLimit.MeasurableFiniteCircuitParent

/-!
# Countable-record measurable global circuit parents

The accepted finite-record selector required a `Fintype` index.  This module
removes that restriction.  An arbitrary nonempty encodable record is searched
by a total natural-number decoder.  The selected entry is a genuine immediate
parent in the record's native component geometry, and the parent-or-self map
is measurable on the whole record environment.

The nesting/alternation input is used only where uniqueness and sign reversal
are asserted.  Nothing here proves same-sign nesting, chooses an exterior
cycle measurably, or glues different signed-circuit records into one
measurable full-plane selector.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent

open Components ComponentBandBridge InfiniteVolume TorusLimit

noncomputable section

namespace FiniteSignedCircuitRecord

variable {ι : Type*} (F : FiniteSignedCircuitRecord ι)

section CountableSelection

variable [Encodable ι] [Nonempty ι]

/-- A total natural-number decoder.  Invalid codes use a fixed default;
valid codes decode exactly by `Encodable.encodek`. -/
noncomputable def globalIndexOfNat (n : ℕ) : ι :=
  (Encodable.decode (α := ι) n).getD (Classical.arbitrary ι)

/-- Every recorded component occurs at some natural-number code. -/
theorem exists_globalIndexOfNat (i : ι) : ∃ n : ℕ, globalIndexOfNat (ι := ι) n = i := by
  exact Encodable.surjective_decode_getD ι (Classical.arbitrary ι) i

/-- Existence of an actual immediate parent in the entire countable record. -/
def HasGlobalParentAt (x : Lattice) (c : ι) (ω : F.EnvironmentOfRecord) : Prop :=
  ∃ p, (F.geometry ω).ConsecutiveAt x c p

omit [Encodable ι] [Nonempty ι] in
/-- The parent-existence event is measurable without any finite-family
restriction. -/
theorem measurableSet_hasGlobalParentAt [Countable ι] (x : Lattice) (c : ι) :
    MeasurableSet {ω : F.EnvironmentOfRecord | F.HasGlobalParentAt x c ω} := by
  exact (Measurable.exists (fun p => F.measurable_consecutiveAt x c p)).setOf

variable {x : Lattice} {c : ι}

/-- A code for an immediate parent exists on the accepted parent subtype. -/
lemma exists_globalParentCode (ω : F.ParentEnvironment x c) :
    ∃ n : ℕ, (F.geometry ω.1).ConsecutiveAt x c (globalIndexOfNat (ι := ι) n) := by
  obtain ⟨p, hp⟩ := ω.2
  obtain ⟨n, rfl⟩ := exists_globalIndexOfNat (ι := ι) p
  exact ⟨n, hp⟩

/-- The least natural code of an actual immediate parent. -/
noncomputable def globalParentCode (ω : F.ParentEnvironment x c) : ℕ :=
  Nat.find (F.exists_globalParentCode ω)

/-- The actual component at the least immediate-parent code. -/
noncomputable def selectedGlobalParent (ω : F.ParentEnvironment x c) : ι :=
  globalIndexOfNat (ι := ι) (F.globalParentCode ω)

/-- The selected entry is an immediate parent, not merely a surrounding
component or an arbitrary decoded index. -/
theorem selectedGlobalParent_consecutive (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).ConsecutiveAt x c (F.selectedGlobalParent ω) := by
  exact Nat.find_spec (F.exists_globalParentCode ω)

/-- Measurability of the complete countable-record parent selector. -/
theorem measurable_selectedGlobalParent [MeasurableSpace ι] :
    Measurable (F.selectedGlobalParent (x := x) (c := c)) := by
  unfold selectedGlobalParent globalParentCode
  apply Measurable.find (fun _ => measurable_const)
  · intro n
    exact ((F.measurable_consecutiveAt x c (globalIndexOfNat (ι := ι) n)).comp
      measurable_subtype_coe).setOf

/-- Uniqueness uses exactly the old explicit nesting input. -/
theorem selectedGlobalParent_eq_of_consecutive
    {N : ∀ ω : F.EnvironmentOfRecord,
      NestingAlternationInputAt (F.geometry ω) x}
    (ω : F.ParentEnvironment x c) {p : ι}
    (hp : (F.geometry ω.1).ConsecutiveAt x c p) :
    F.selectedGlobalParent ω = p :=
  F.consecutive_parent_unique (N := N) ω
    (F.selectedGlobalParent_consecutive ω) hp

/-- The selected parent strictly contains the child's actual Jordan interior. -/
theorem selectedGlobalParent_prec (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).Prec c (F.selectedGlobalParent ω) :=
  (F.selectedGlobalParent_consecutive ω).2.2.1

/-- No active record component lies strictly between the child and its
selected parent. -/
theorem selectedGlobalParent_no_intermediate (ω : F.ParentEnvironment x c)
    {e : ι} (he : (F.geometry ω.1).Active e x)
    (hce : (F.geometry ω.1).Prec c e)
    (hep : (F.geometry ω.1).Prec e (F.selectedGlobalParent ω)) : False :=
  (F.selectedGlobalParent_consecutive ω).2.2.2 e he ⟨hce, hep⟩

/-- The selected parent's native potential is the potential of the component
at its seed, with the same finite-component witness as the record. -/
theorem selectedGlobalParent_potential_eq (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).potential (F.selectedGlobalParent ω) =
      componentPotential (normalizedHeight ω.1.1)
        (F.seed (F.selectedGlobalParent ω)) (F.finite ω.1 (F.selectedGlobalParent ω)) := rfl

/-- The selected parent's discrete dual fill is the native seeded fill. -/
theorem selectedGlobalParent_fill_eq (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).fill (F.selectedGlobalParent ω) =
      planeFill (normalizedHeight ω.1.1)
        (F.seed (F.selectedGlobalParent ω)) (F.finite ω.1 (F.selectedGlobalParent ω)) := rfl

/-- Exact sign reversal under, and only under, the supplied nesting and
alternation interface. -/
theorem selectedGlobalParent_sign_reversal
    {N : ∀ ω : F.EnvironmentOfRecord,
      NestingAlternationInputAt (F.geometry ω) x}
    (ω : F.ParentEnvironment x c) :
    (F.geometry ω.1).boundarySign (F.selectedGlobalParent ω) =
      -(F.geometry ω.1).boundarySign c :=
  (N ω.1).sign_alternation (F.selectedGlobalParent_consecutive ω)

/-- A total parent-or-self map on the whole signed-record environment.  Self
is returned precisely when no immediate parent exists and carries no nesting
assertion. -/
noncomputable def globalParentOrSelf (x : Lattice) (c : ι)
    (ω : F.EnvironmentOfRecord) : ι :=
  if h : F.HasGlobalParentAt x c ω then
    F.selectedGlobalParent (x := x) (c := c) ⟨ω, h⟩ else c

/-- The total map is measurable on the whole record, not just on a finite
family or on a separately sampled parent subtype. -/
theorem measurable_globalParentOrSelf [MeasurableSpace ι] (x : Lattice) (c : ι) :
    Measurable (F.globalParentOrSelf x c) := by
  unfold globalParentOrSelf
  exact Measurable.dite
    (f := fun ω : F.ParentEnvironment x c => F.selectedGlobalParent ω)
    (g := fun _ω : {ω : F.EnvironmentOfRecord | ¬F.HasGlobalParentAt x c ω} => c)
    F.measurable_selectedGlobalParent measurable_const
    (F.measurableSet_hasGlobalParentAt x c)

/-- On the parent event the total map returns an actual immediate parent. -/
theorem globalParentOrSelf_consecutive (ω : F.EnvironmentOfRecord)
    (h : F.HasGlobalParentAt x c ω) :
    (F.geometry ω).ConsecutiveAt x c (F.globalParentOrSelf x c ω) := by
  rw [globalParentOrSelf, dif_pos h]
  exact F.selectedGlobalParent_consecutive ⟨ω, h⟩

/-- Strict Jordan nesting for the total map whenever a parent exists. -/
theorem globalParentOrSelf_prec (ω : F.EnvironmentOfRecord)
    (h : F.HasGlobalParentAt x c ω) :
    (F.geometry ω).Prec c (F.globalParentOrSelf x c ω) :=
  (F.globalParentOrSelf_consecutive ω h).2.2.1

/-- The no-intermediate clause for the total map. -/
theorem globalParentOrSelf_no_intermediate (ω : F.EnvironmentOfRecord)
    (h : F.HasGlobalParentAt x c ω) {e : ι}
    (he : (F.geometry ω).Active e x)
    (hce : (F.geometry ω).Prec c e)
    (hep : (F.geometry ω).Prec e (F.globalParentOrSelf x c ω)) : False :=
  (F.globalParentOrSelf_consecutive ω h).2.2.2 e he ⟨hce, hep⟩

/-- The total selector is the unique immediate parent under the explicit
nesting interface. -/
theorem globalParentOrSelf_eq_of_consecutive
    {N : ∀ ω : F.EnvironmentOfRecord,
      NestingAlternationInputAt (F.geometry ω) x}
    (ω : F.EnvironmentOfRecord) {p : ι}
    (hp : (F.geometry ω).ConsecutiveAt x c p) :
    F.globalParentOrSelf x c ω = p := by
  have h : F.HasGlobalParentAt x c ω := ⟨p, hp⟩
  rw [globalParentOrSelf, dif_pos h]
  exact F.selectedGlobalParent_eq_of_consecutive (N := N) ⟨ω, h⟩ hp

/-- Native potential reconstruction at the globally selected parent. -/
theorem globalParentOrSelf_potential_eq (ω : F.EnvironmentOfRecord)
    (_h : F.HasGlobalParentAt x c ω) :
    (F.geometry ω).potential (F.globalParentOrSelf x c ω) =
      componentPotential (normalizedHeight ω.1)
        (F.seed (F.globalParentOrSelf x c ω))
        (F.finite ω (F.globalParentOrSelf x c ω)) := rfl

/-- Native dual-fill reconstruction at the globally selected parent. -/
theorem globalParentOrSelf_fill_eq (ω : F.EnvironmentOfRecord)
    (_h : F.HasGlobalParentAt x c ω) :
    (F.geometry ω).fill (F.globalParentOrSelf x c ω) =
      planeFill (normalizedHeight ω.1)
        (F.seed (F.globalParentOrSelf x c ω))
        (F.finite ω (F.globalParentOrSelf x c ω)) := rfl

/-- Sign reversal for the total map, retaining the nesting/alternation input. -/
theorem globalParentOrSelf_sign_reversal
    {N : ∀ ω : F.EnvironmentOfRecord,
      NestingAlternationInputAt (F.geometry ω) x}
    (ω : F.EnvironmentOfRecord) (h : F.HasGlobalParentAt x c ω) :
    (F.geometry ω).boundarySign (F.globalParentOrSelf x c ω) =
      -(F.geometry ω).boundarySign c :=
  (N ω).sign_alternation (F.globalParentOrSelf_consecutive ω h)

/-- Off the parent event the transparent default is exactly the child. -/
theorem globalParentOrSelf_eq_self (ω : F.EnvironmentOfRecord)
    (h : ¬F.HasGlobalParentAt x c ω) : F.globalParentOrSelf x c ω = c := by
  rw [globalParentOrSelf, dif_neg h]

end CountableSelection

end FiniteSignedCircuitRecord

end
end SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent
