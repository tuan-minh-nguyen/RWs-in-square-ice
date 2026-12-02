import SquareIce.TorusLimit.MeasurableFiniteCircuitParent
import SquareIce.Components.FiniteParentExternalBoundaryClient

/-!
# Native charged client of finite-record parent selection

The two actual NestedTent components provide a nonempty two-entry signed-
circuit record. Both are active at the inner odd face. The selected parent of
the radius-three child is exactly the radius-five component, its Jordan
interior is strictly larger, and its negative sign reverses the child's
positive sign. No probability or full-plane nesting assertion is made.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent

open Components ComponentBandBridge InfiniteVolume
open NestedParentExternalBoundary

noncomputable section

/-- The native two-component signed-circuit record. -/
def nestedPairRecord : FiniteSignedCircuitRecord (Fin 2) where
  seed := NestedTent.pairSeed
  sign := ![1, -1]
  sign_values i := by fin_cases i <;> norm_num
  circuit := ![NestedTent.innerExternalCircuit, NestedTent.childExternalCircuit]
  circuit_pos i := by
    fin_cases i <;>
      norm_num [NestedTent.innerExternalCircuit, NestedTent.childExternalCircuit]

namespace nestedPairRecord

/-- The fixed record has the proved strict native Jordan nesting. -/
theorem prec_zero_one (ω : nestedPairRecord.EnvironmentOfRecord) :
    (nestedPairRecord.geometry ω).Prec 0 1 := by
  change boundedComplementInterior
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) ⊂
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit)
  exact inner_externalInterior_ssubset_child

/-- On this two-entry record the total nesting and sign-reversal interface is
checked directly. It is not assumed for arbitrary actual components. -/
theorem nestingInput (ω : nestedPairRecord.EnvironmentOfRecord) :
    NestingAlternationInputAt (nestedPairRecord.geometry ω) NestedTent.seedInner where
  nested := by
    intro c d _hc _hd
    fin_cases c <;> fin_cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (prec_zero_one ω))
    · exact Or.inr (Or.inr (prec_zero_one ω))
    · exact Or.inl rfl
  sign_alternation := by
    intro c d h
    fin_cases c <;> fin_cases d
    · exact False.elim (h.2.2.1.2 Set.Subset.rfl)
    · rfl
    · exact False.elim ((prec_zero_one ω).2 h.2.2.1.1)
    · exact False.elim (h.2.2.1.2 Set.Subset.rfl)

/-- The real NestedTent ice environment carries the complete finite record. -/
theorem valid_actualTripleEnvironment :
    nestedPairRecord.Valid actualTripleEnvironment := by
  intro i
  fin_cases i
  · change FiniteComponentAt NestedTent.seedInner actualTripleEnvironment ∧
      SignedAgreementCircuit (normalizedHeight actualTripleEnvironment) 1
        NestedTent.innerExternalCircuit
    simp only [FiniteComponentAt, normalizedHeight_actualTripleEnvironment]
    exact ⟨NestedTent.finite_inner, NestedTent.signedCircuit_innerExternalCircuit⟩
  · change FiniteComponentAt NestedTent.seedChild actualTripleEnvironment ∧
      SignedAgreementCircuit (normalizedHeight actualTripleEnvironment) (-1)
        NestedTent.childExternalCircuit
    simp only [FiniteComponentAt, normalizedHeight_actualTripleEnvironment]
    exact ⟨NestedTent.finite_child, NestedTent.signedCircuit_childExternalCircuit⟩

/-- The valid native record environment. -/
def actualRecord : nestedPairRecord.EnvironmentOfRecord :=
  ⟨actualTripleEnvironment, valid_actualTripleEnvironment⟩

/-- Both recorded components are active at the common face and consecutive in
the actual Jordan order. -/
theorem actual_consecutive :
    (nestedPairRecord.geometry actualRecord).ConsecutiveAt NestedTent.seedInner 0 1 := by
  refine ⟨?_, ?_, prec_zero_one actualRecord, ?_⟩
  · change componentPotential (normalizedHeight actualTripleEnvironment)
      NestedTent.seedInner _ NestedTent.seedInner ≠ 0
    simpa only [normalizedHeight_actualTripleEnvironment] using
      NestedTent.inner_active_at_seedInner
  · change componentPotential (normalizedHeight actualTripleEnvironment)
      NestedTent.seedChild _ NestedTent.seedInner ≠ 0
    simpa only [normalizedHeight_actualTripleEnvironment] using
      NestedTent.child_active_at_seedInner
  · intro e _he hbetween
    fin_cases e
    · exact hbetween.1.2 Set.Subset.rfl
    · exact hbetween.2.2 Set.Subset.rfl

/-- Nonvacuity of the parent-selection subtype. -/
def actualParentEnvironment :
    nestedPairRecord.ParentEnvironment NestedTent.seedInner 0 :=
  ⟨actualRecord, ⟨1, actual_consecutive⟩⟩

/-- The coded measurable selector computes the actual outer component. -/
theorem selectedParent_eq_one :
    nestedPairRecord.selectedParent actualParentEnvironment = 1 :=
  nestedPairRecord.selectedParent_eq_of_consecutive
    (N := fun ω => nestingInput ω) actualParentEnvironment actual_consecutive

/-- The selected parent carries the full native consecutive-parent relation. -/
theorem selectedParent_consecutive_native :
    (nestedPairRecord.geometry actualRecord).ConsecutiveAt NestedTent.seedInner 0 1 := by
  have h := nestedPairRecord.selectedParent_consecutive actualParentEnvironment
  rw [selectedParent_eq_one] at h
  exact h

/-- The selected parent strictly contains the child's Jordan interior. -/
theorem selectedParent_prec_native :
    (nestedPairRecord.geometry actualRecord).Prec 0 1 := by
  have h := nestedPairRecord.selectedParent_prec actualParentEnvironment
  rw [selectedParent_eq_one] at h
  exact h

/-- The selected parent's actual external sign is the negative of the child's. -/
theorem selectedParent_sign_reversal_native :
    (nestedPairRecord.geometry actualRecord).boundarySign 1 =
      -(nestedPairRecord.geometry actualRecord).boundarySign 0 := by
  have h := nestedPairRecord.selectedParent_sign_reversal
    (N := fun ω => nestingInput ω) actualParentEnvironment
  rw [selectedParent_eq_one] at h
  exact h

/-- The underlying signed circuit really has the selected parent's negative
sign, rather than a sign assigned only in the geometry structure. -/
theorem selectedParent_signedCircuit_negative :
    SignedAgreementCircuit (normalizedHeight actualTripleEnvironment) (-1)
      NestedTent.childExternalCircuit := by
  simpa only [normalizedHeight_actualTripleEnvironment] using
    NestedTent.signedCircuit_childExternalCircuit

/-- General measurability specializes to the native finite parent selector. -/
theorem measurable_selectedParent_native :
    Measurable (nestedPairRecord.selectedParent
      (x := NestedTent.seedInner) (c := 0)) :=
  nestedPairRecord.measurable_selectedParent

end nestedPairRecord

end
end SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent
