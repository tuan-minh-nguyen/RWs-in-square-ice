import SquareIce.TorusLimit.WindingNonMeasurability

set_option maxRecDepth 8000
set_option linter.style.haveILetI false

/-!
# A strict both-zero completion gap on the actual eight-torus

The canonical E8 fixed-fibre cardinality cannot be reused as the cardinality
of its both-zero-winding subfibre.  We exhibit one fixed even-spin/open-edge
fibre containing a supported completion in each winding sector.  This is an
obstruction to applying the E8 conditional FKG tower after the zero-winding
filtration without a new projected-law identity; it is not an association
counterexample.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction

open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

/-- Validity in the fixed spin fibre together with realization by a literal
both-zero-winding source state. Full spins determine the source state on an
even torus, but the source existential retains the intended meaning on every
torus. -/
def ValidBothZeroSpinCompletion {L : ℕ} [NeZero L] (s : SpinState L) : Prop :=
  ValidOddSpinCompletion s ∧
    ∃ a : State L, toSpinState a = s ∧ a ∈ zeroWindingEvent L

lemma validOddSpinCompletion_of_validBothZero {L : ℕ} [NeZero L]
    {s : SpinState L} (hs : ValidBothZeroSpinCompletion s) :
    ValidOddSpinCompletion s := hs.1

lemma admissible_of_stateWeight_one_eq_one {L : ℕ} [NeZero L]
    (a : State L) (ha : stateWeight 1 a = 1) :
    Admissible (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2 := by
  by_contra h
  simp [stateWeight, auxiliaryWeight, h] at ha

lemma validOddSpinCompletion_toSpinState {L : ℕ} [NeZero L] (hL : Even L)
    (a : State L) :
    Admissible (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2 →
      ValidOddSpinCompletion (toSpinState a) := by
  intro ha
  constructor
  · apply (isE8SpinField_iff_exists_torusSpin hL (torusSpin a.1)).mpr
    exact ⟨a.1, rfl⟩
  · simpa only [toSpinState, OddSpinCompletion.spinEvenAgreements_torusSpin hL,
      OddSpinCompletion.spinOddAgreements_torusSpin hL] using ha

lemma validBothZeroSpinCompletion_toSpinState {L : ℕ} [NeZero L] (hL : Even L)
    (a : State L) (ha : a ∈ zeroWindingEvent L) :
    Admissible (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2 →
      ValidBothZeroSpinCompletion (toSpinState a) := by
  intro hadm
  exact ⟨validOddSpinCompletion_toSpinState hL a hadm, a, rfl, ha⟩

/-- One canonical fixed even-spin/open-edge fibre has a strictly positive
both-zero completion family and a strictly larger E8 completion family. -/
theorem exists_fixed_fibre_zero_lt_e8_completionCount :
    ∃ τ : Vertex 8 → Bool, ∃ B : Finset (Vertex 8),
      spinEvenAgreements τ = B ∧
      0 < validCompletionCount (FixedEvenSpinEvent τ B)
          ValidBothZeroSpinCompletion ∧
      validCompletionCount (FixedEvenSpinEvent τ B)
          ValidBothZeroSpinCompletion < oddSpinCompletionCount τ B := by
  classical
  obtain ⟨a, b, hAB, hspin, haZ, hbN, hwa, hwb⟩ :=
    exists_states_sameEvenSpins_edges_winding_collision
  let τ : Vertex 8 → Bool := torusSpin a.1
  let B : Finset (Vertex 8) := a.2
  have hBA : a.2 = evenAgreements a.1.1.1 := by
    by_contra hne
    rw [stateWeight, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _,
      if_neg hne] at hwa
    norm_num at hwa
  have hA : spinEvenAgreements τ = B :=
    (OddSpinCompletion.spinEvenAgreements_torusSpin (by decide) a.1).trans hBA.symm
  have hadmA := admissible_of_stateWeight_one_eq_one a hwa
  have hadmB := admissible_of_stateWeight_one_eq_one b hwb
  have hsa : toSpinState a ∈ FixedEvenSpinEvent τ B := by
    exact ⟨fun _ _ => rfl, rfl⟩
  have hsb : toSpinState b ∈ FixedEvenSpinEvent τ B := by
    exact ⟨hspin, hAB.symm⟩
  have hva : ValidBothZeroSpinCompletion (toSpinState a) :=
    validBothZeroSpinCompletion_toSpinState (by decide) a haZ hadmA
  have hvb : ValidOddSpinCompletion (toSpinState b) :=
    validOddSpinCompletion_toSpinState (by decide) b hadmB
  have hnvb : ¬ ValidBothZeroSpinCompletion (toSpinState b) := by
    rintro ⟨-, b', hb', hbZ⟩
    have heq : b' = b := toSpinState_injective (by decide) hb'
    exact hbN (heq ▸ hbZ)
  let Z := {s : SpinState 8 // s ∈ FixedEvenSpinEvent τ B ∧
    ValidBothZeroSpinCompletion s}
  let E := {s : SpinState 8 // s ∈ FixedEvenSpinEvent τ B ∧
    ValidOddSpinCompletion s}
  letI : Fintype Z := Fintype.ofFinite Z
  letI : Fintype E := Fintype.ofFinite E
  let f : Z → E := fun s => ⟨s.1, s.2.1,
    validOddSpinCompletion_of_validBothZero s.2.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : E => z.1) hxy
  have hbE : (⟨toSpinState b, hsb, hvb⟩ : E) ∉ Set.range f := by
    rintro ⟨z, hz⟩
    have hval : z.1 = toSpinState b := congrArg (fun e : E => e.1) hz
    exact hnvb (hval ▸ z.2.2)
  letI : Nonempty Z := ⟨⟨toSpinState a, hsa, hva⟩⟩
  refine ⟨τ, B, hA, ?_, ?_⟩
  · rw [validCompletionCount_eq_card_subtype]
    change 0 < Nat.card Z
    exact Nat.card_pos
  · rw [validCompletionCount_eq_card_subtype,
      oddSpinCompletionCount_eq_card_subtype]
    change Nat.card Z < Nat.card E
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem f hf hbE

/-- At square ice, the canonical raw fixed-fibre mass is strictly larger than
the cardinality of its both-zero completion subfamily. -/
theorem exists_fixed_fibre_raw_mass_ne_bothZero_count :
    ∃ τ : Vertex 8 → Bool, ∃ B : Finset (Vertex 8),
      validCompletionCount (FixedEvenSpinEvent τ B)
          ValidBothZeroSpinCompletion <
        ((finEventWeight (spinStateWeight 1) (FixedEvenSpinEvent τ B) : ℝ≥0) : ℝ) := by
  obtain ⟨τ, B, hA, _, hlt⟩ := exists_fixed_fibre_zero_lt_e8_completionCount
  refine ⟨τ, B, ?_⟩
  rw [finEventWeight_spinStateWeight_fixedEvenSpinEvent (by decide)]
  simp only [evenSpinOpenWeight, hA, Finset.sdiff_self, Finset.card_empty,
    pow_zero, inv_one, one_pow, one_mul, NNReal.coe_natCast, mul_one]
  exact (Nat.cast_lt (α := ℝ)).mpr hlt

end SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction
