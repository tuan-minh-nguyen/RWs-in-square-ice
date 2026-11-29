import SquareIce.TorusLimit.FrozenFibreObstruction
import SquareIce.TorusLimit.WindingNonMeasurability

/-!
# An actual charged frozen fibre for the start-side blocker

The period-four height already used for the winding-measurability collision has
constant-sum diagonals of heights zero and minus two.  Two explicit diagonals
are therefore a positive and a negative width-one crossing.  On its 64-torus
realization, the next even ordered event is nonempty.  With the empty
resampling domain, this makes the canonical frozen-fibre obstruction an
actual pointwise nonexistence statement for a positive local decrement.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.ChargedFrozenFibre

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.FrozenFibreObstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

noncomputable section

/-- The period-four height descends to the 64-torus. -/
noncomputable def chargedTorusHeight : TorusHeight 64 where
  val := ⟨periodicHeight, periodicHeight_zero, periodicHeight_oneLipschitz⟩
  property x := by
    constructor
    · simpa using periodicHeight_eq_add_periods x 8 0
    · simpa using periodicHeight_eq_add_periods x 0 8

/-- An actual both-zero-winding realization of `periodicHeight`. -/
noncomputable def chargedState : ZeroWindingEnvironment 64 :=
  zeroWindingEnvironmentOfHeight 64 chargedTorusHeight

noncomputable instance chargedNonempty : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨chargedState⟩

lemma normalizedHeight_chargedState :
    normalizedHeight (periodicLift chargedState.1) = periodicHeight := by
  have hlift : periodicLift chargedState.1 = torusHeightEnvironment chargedTorusHeight :=
    torusHeightEnvironment_eq_periodicLift 64 chargedTorusHeight
  rw [hlift, normalizedHeight_torusHeightEnvironment]
  rfl

/-- A width-one positive diagonal at height zero. -/
def chargedPlusPath : List Lattice := [(1, 3), (2, 2)]

/-- A width-one negative diagonal at height minus two. -/
def chargedMinusPath : List Lattice := [(1, 1), (2, 0)]

lemma chargedPlusPath_signed : SignedAgreementPath periodicHeight 1 chargedPlusPath := by
  norm_num [chargedPlusPath, SignedAgreementPath, AgreementDiagonal,
    periodicHeight, triangle, evenSpin, signPow, DiagonalAdjacent, EvenFace]

lemma chargedMinusPath_signed : SignedAgreementPath periodicHeight (-1) chargedMinusPath := by
  norm_num [chargedMinusPath, SignedAgreementPath, AgreementDiagonal,
    periodicHeight, triangle, evenSpin, signPow, DiagonalAdjacent, EvenFace]

lemma chargedPlusPath_crosses :
    CrossesFrom (SignedAgreementPath periodicHeight) 0 1 0 1 (1, 3) := by
  refine ⟨chargedPlusPath, (2, 2), by norm_num [chargedPlusPath],
    by norm_num [chargedPlusPath], ?_, ?_, ?_, chargedPlusPath_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [chargedPlusPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

lemma chargedMinusPath_crosses :
    CrossesFrom (SignedAgreementPath periodicHeight) 0 1 0 (-1) (1, 1) := by
  refine ⟨chargedMinusPath, (2, 0), by norm_num [chargedMinusPath],
    by norm_num [chargedMinusPath], ?_, ?_, ?_, chargedMinusPath_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [chargedMinusPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

/-- The realized height has an ordered positive-then-negative crossing pair. -/
theorem chargedHeight_hasOrderedCrossings_two :
    HasOrderedCrossings periodicHeight 0 1 0 1 2 := by
  rw [← hasOrderedCrossingIndices_iff]
  let w : Fin 2 → ℕ := ![21, 23]
  refine ⟨w, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [w]
  · intro i
    fin_cases i
    · refine ⟨by norm_num [orderedStartBound, w], (1, 3),
        chargedPlusPath_crosses, ?_⟩
      norm_num [w, crossingOrder]
    · refine ⟨by norm_num [orderedStartBound, w], (1, 1),
        chargedMinusPath_crosses, ?_⟩
      norm_num [w, crossingOrder]

/-- The concrete next even event is charged by `chargedState`. -/
theorem chargedState_mem_next :
    chargedState ∈ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 := by
  change HasOrderedCrossingsOn (TorusSignedAgreementPath chargedState) 0
    (crossingN 8) 0 1 2
  rw [torusHasOrderedCrossings_iff chargedState 0 0 1 2 (by norm_num [crossingN]),
    normalizedHeight_chargedState]
  simpa [crossingN] using chargedHeight_hasOrderedCrossings_two

/-- On the empty-domain fibre already charged by the next crossing, the actual
start-side local inequality forces `δ ≤ 0`. -/
theorem delta_nonpos_of_chargedState_emptyDomain (δ : ℝ)
    (hlocal : δ *
        (zeroWindingExteriorConditionalLaw 64 ∅ chargedState).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ Set.univ) ≤
      (zeroWindingExteriorConditionalLaw 64 ∅ chargedState).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ Set.univ)) : δ ≤ 0 := by
  apply delta_nonpos_of_startSideBlock_fiberwise_block_at_of_rectangle_disjoint
    (∅ : Set Lattice) 0 8 0 0 δ Set.univ (by norm_num [crossingN])
    (by simp) (by intro ω η h; rfl) chargedState_mem_next (Set.mem_univ _)
  simpa [crossingN] using hlocal

/-- In particular, no positive constant satisfies the all-fibre local
start-side inequality for the empty domain and trivial remote event. -/
theorem no_positive_emptyDomain_startSideBlock_fiberwise :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ZeroWindingEnvironment 64,
      δ * (zeroWindingExteriorConditionalLaw 64 ∅ ω).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ Set.univ) ≤
        (zeroWindingExteriorConditionalLaw 64 ∅ ω).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ Set.univ) := by
  rintro ⟨δ, hδ, hlocal⟩
  exact (not_lt_of_ge (delta_nonpos_of_chargedState_emptyDomain δ (hlocal chargedState))) hδ

end

end SquareIce.TorusLimit.ChargedFrozenFibre
