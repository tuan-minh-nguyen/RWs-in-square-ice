import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ConditionalProbability

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal

namespace SquareIce.FixedTimePoisson

variable {Ω ι α β : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A common conditional law on a countable AE measurable partition deconditions to the
same law. Null strata are allowed. -/
theorem hasLaw_of_conditional_aePartition [Countable ι] [MeasurableSpace α]
    [IsProbabilityMeasure P] {X : Ω → α} {ν : Measure α} {E : ι → Set Ω}
    (hX : AEMeasurable X P) (hE : ∀ k, MeasurableSet (E k))
    (hdisjoint : Pairwise (Function.onFun (AEDisjoint P) E))
    (hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k)
    (hcond : ∀ k, P (E k) ≠ 0 → HasLaw X ν P[|E k]) :
    HasLaw X ν P := by
  refine ⟨hX, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hX hB]
  let A : Set Ω := X ⁻¹' B
  have hA : ∀ k, NullMeasurableSet (E k ∩ A) P := fun k ↦
    (hE k).nullMeasurableSet.inter (hX.nullMeasurableSet_preimage hB)
  have hdA : Pairwise (Function.onFun (AEDisjoint P) (fun k ↦ E k ∩ A)) := by
    intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hAU : A =ᵐ[P] ⋃ k, E k ∩ A := by
    filter_upwards [hcover] with ω hω
    apply propext
    constructor
    · intro hωA
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact mem_iUnion.mpr ⟨k, hk, hωA⟩
    · intro hω
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact hk.2
  have hP_union : P (⋃ k, E k) = 1 := by
    have hU : (⋃ k, E k) =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hcover] with ω hω
      apply propext
      exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
    rw [measure_congr hU, measure_univ]
  have hsum : ∑' k, P (E k) = 1 := by
    calc
      _ = P (⋃ k, E k) :=
        (measure_iUnion₀ hdisjoint (fun k ↦ (hE k).nullMeasurableSet)).symm
      _ = 1 := hP_union
  have hsection : ∀ k, P (E k ∩ A) = P (E k) * ν B := by
    intro k
    by_cases hk : P (E k) = 0
    · rw [hk, zero_mul]
      exact measure_mono_null inter_subset_left hk
    · have hc := (hcond k hk).measure_eq (p := fun x ↦ x ∈ B) hB
      change P[|E k] A = ν B at hc
      rw [← cond_mul_eq_inter (hE k) A P, hc, mul_comm]
  calc
    P (X ⁻¹' B) = P A := rfl
    _ = P (⋃ k, E k ∩ A) := measure_congr hAU
    _ = ∑' k, P (E k ∩ A) := measure_iUnion₀ hdA hA
    _ = ∑' k, P (E k) * ν B := tsum_congr hsection
    _ = (∑' k, P (E k)) * ν B := ENNReal.tsum_mul_right
    _ = ν B := by rw [hsum, one_mul]

/-- Conditional independence on every stratum of a countable AE measurable partition, plus a
common conditional law for the right-hand variable, implies unconditional independence. -/
theorem indepFun_of_conditional_aePartition [Countable ι]
    [MeasurableSpace α] [MeasurableSpace β] [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {ν : Measure β} {E : ι → Set Ω}
    (hX : Measurable X) (hY : Measurable Y) (hE : ∀ k, MeasurableSet (E k))
    (hdisjoint : Pairwise (Function.onFun (AEDisjoint P) E))
    (hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k)
    (hcondlaw : ∀ k, P (E k) ≠ 0 → HasLaw Y ν P[|E k])
    (hcondindep : ∀ k, P (E k) ≠ 0 → IndepFun X Y P[|E k]) :
    IndepFun X Y P := by
  have hYlaw : HasLaw Y ν P :=
    hasLaw_of_conditional_aePartition hY.aemeasurable hE hdisjoint hcover hcondlaw
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let Z : Set Ω := X ⁻¹' A ∩ Y ⁻¹' B
  have hZ : ∀ k, NullMeasurableSet (E k ∩ Z) P := fun k ↦
    (hE k).nullMeasurableSet.inter ((hX hA).inter (hY hB)).nullMeasurableSet
  have hdZ : Pairwise (Function.onFun (AEDisjoint P) (fun k ↦ E k ∩ Z)) := by
    intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hZU : Z =ᵐ[P] ⋃ k, E k ∩ Z := by
    filter_upwards [hcover] with ω hω
    apply propext
    constructor
    · intro hωZ
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact mem_iUnion.mpr ⟨k, hk, hωZ⟩
    · intro hω
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact hk.2
  have hsection : ∀ k, P (E k ∩ Z) = P (E k ∩ X ⁻¹' A) * ν B := by
    intro k
    by_cases hk : P (E k) = 0
    · have hleft : P (E k ∩ Z) = 0 := measure_mono_null inter_subset_left hk
      have hright : P (E k ∩ X ⁻¹' A) = 0 := measure_mono_null inter_subset_left hk
      rw [hleft, hright, zero_mul]
    · have hc := (hcondlaw k hk).measure_eq (p := fun y ↦ y ∈ B) hB
      change P[|E k] (Y ⁻¹' B) = ν B at hc
      have hi := (hcondindep k hk).measure_inter_preimage_eq_mul A B hA hB
      calc
        P (E k ∩ Z) = P[|E k] Z * P (E k) := by
          rw [cond_mul_eq_inter (hE k) Z P]
        _ = (P[|E k] (X ⁻¹' A) * P[|E k] (Y ⁻¹' B)) * P (E k) := by rw [hi]
        _ = (P[|E k] (X ⁻¹' A) * ν B) * P (E k) := by rw [hc]
        _ = (P[|E k] (X ⁻¹' A) * P (E k)) * ν B := by ac_rfl
        _ = P (E k ∩ X ⁻¹' A) * ν B := by rw [cond_mul_eq_inter (hE k)]
  let W : Set Ω := X ⁻¹' A
  have hWU : W =ᵐ[P] ⋃ k, E k ∩ W := by
    filter_upwards [hcover] with ω hω
    apply propext
    constructor
    · intro hωW
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact mem_iUnion.mpr ⟨k, hk, hωW⟩
    · intro hω
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact hk.2
  have hdW : Pairwise (Function.onFun (AEDisjoint P) (fun k ↦ E k ∩ W)) := by
    intro i j hij
    exact (hdisjoint hij).mono inter_subset_left inter_subset_left
  have hW : ∀ k, NullMeasurableSet (E k ∩ W) P := fun k ↦
    (hE k).nullMeasurableSet.inter (hX hA).nullMeasurableSet
  calc
    P (X ⁻¹' A ∩ Y ⁻¹' B) = P Z := rfl
    _ = P (⋃ k, E k ∩ Z) := measure_congr hZU
    _ = ∑' k, P (E k ∩ Z) := measure_iUnion₀ hdZ hZ
    _ = ∑' k, P (E k ∩ X ⁻¹' A) * ν B := tsum_congr hsection
    _ = (∑' k, P (E k ∩ W)) * ν B := ENNReal.tsum_mul_right
    _ = P (⋃ k, E k ∩ W) * ν B := by rw [measure_iUnion₀ hdW hW]
    _ = P W * ν B := by rw [← measure_congr hWU]
    _ = P (X ⁻¹' A) * P (Y ⁻¹' B) := by
      have hc := hYlaw.measure_eq (p := fun y ↦ y ∈ B) hB
      change P (Y ⁻¹' B) = ν B at hc
      exact congrArg (fun c ↦ P W * c) hc.symm

end SquareIce.FixedTimePoisson
