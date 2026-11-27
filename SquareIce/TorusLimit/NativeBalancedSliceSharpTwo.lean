import SquareIce.TorusLimit.NativeWindingConditioningDefect
import SquareIce.TorusLimit.OrderedBalancedSliceEstimateClient

/-!
# A sharp native two-slice estimate on the two-torus

This is a finite-volume result on the actual rectangular square-ice law, not an
asymptotic slice construction.  Every two-slice family contained in
`RectBalanced` whose two conditional success probabilities have a common lower
bound `ε ≤ 1` satisfies `ε ≤ 1/3`.  The explicit slices below attain `1/3`.
They contain exactly six and four actual configurations, and their union is
the ten-configuration balanced sector.

The finite arrow computations use the reviewed `SixVertexBridge` equivalence
and kernel `decide`; no extra state space or substitute law is used.
DKKLM Lemma 18.7 is not invoked.  In particular this does not produce
the size-uniform family required for a diagonal infinite-volume limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedSliceSharpTwo

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate
open SquareIce.Environment.Torus.SixVertexBridge

noncomputable section

/-- Computational arrow presentation of the actual rectangular two-torus. -/
def twoTorusArrowEquiv : RectIceEnvironment 2 2 ≃
    {ω : ArrowConfig 2 2 // ω.IceRule} :=
  (squareIceEnvironmentEquiv 2).trans (iceEnvironmentEquiv 1)

/-- Data for six states: one four-state row-stripe sector or either transposed
checkerboard.  The coordinates are literal horizontal arrows on the two-torus. -/
def twoSliceZeroData (ω : ArrowConfig 2 2) : Prop :=
  ((ω.horiz (0, 0) = true ∧ ω.horiz (0, 1) = false ∧
      ω.horiz (1, 0) = true ∧ ω.horiz (1, 1) = false) ∨
    ω.horiz (0, 0) ≠ ω.horiz (1, 0))

/-- Data for the complementary four-state row-stripe sector. -/
def twoSliceOneData (ω : ArrowConfig 2 2) : Prop :=
  ω.horiz (0, 0) = false ∧ ω.horiz (0, 1) = true ∧
    ω.horiz (1, 0) = false ∧ ω.horiz (1, 1) = true

/-- First explicit native slice on the actual rectangular two-torus. -/
def twoSliceZero (ω : RectIceEnvironment 2 2) : Prop :=
  twoSliceZeroData (twoTorusArrowEquiv ω).1

/-- Second explicit native slice on the actual rectangular two-torus. -/
def twoSliceOne (ω : RectIceEnvironment 2 2) : Prop :=
  twoSliceOneData (twoTorusArrowEquiv ω).1

/-- Boolean decidability of the first arrow-pattern predicate. -/
instance decidableTwoSliceZeroData (ω : ArrowConfig 2 2) :
    Decidable (twoSliceZeroData ω) := by
  unfold twoSliceZeroData
  infer_instance

/-- Boolean decidability of the second arrow-pattern predicate. -/
instance decidableTwoSliceOneData (ω : ArrowConfig 2 2) :
    Decidable (twoSliceOneData ω) := by
  unfold twoSliceOneData
  infer_instance

/-- Decidability of the first native slice predicate. -/
instance decidableTwoSliceZero (ω : RectIceEnvironment 2 2) :
    Decidable (twoSliceZero ω) := by
  unfold twoSliceZero
  infer_instance

/-- Decidability of the second native slice predicate. -/
instance decidableTwoSliceOne (ω : RectIceEnvironment 2 2) :
    Decidable (twoSliceOne ω) := by
  unfold twoSliceOne
  infer_instance

/-- Finite decidability of rectangular balancedness at size two. -/
instance decidableRectBalancedTwo (ω : RectIceEnvironment 2 2) :
    Decidable (RectBalanced ω) := by
  unfold RectBalanced
  infer_instance

/-- The first slice has exactly six actual configurations. -/
theorem card_twoSliceZero :
    Fintype.card {ω : RectIceEnvironment 2 2 // twoSliceZero ω} = 6 := by
  let e : {ω : RectIceEnvironment 2 2 // twoSliceZero ω} ≃
      {ω : {ω : ArrowConfig 2 2 // ω.IceRule} // twoSliceZeroData ω.1} :=
    Equiv.subtypeEquiv twoTorusArrowEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr e]
  decide

/-- The second slice has exactly four actual configurations. -/
theorem card_twoSliceOne :
    Fintype.card {ω : RectIceEnvironment 2 2 // twoSliceOne ω} = 4 := by
  let e : {ω : RectIceEnvironment 2 2 // twoSliceOne ω} ≃
      {ω : {ω : ArrowConfig 2 2 // ω.IceRule} // twoSliceOneData ω.1} :=
    Equiv.subtypeEquiv twoTorusArrowEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr e]
  decide

/-- Every first-slice state is balanced. -/
theorem balanced_of_twoSliceZero (ω : RectIceEnvironment 2 2)
    (h : twoSliceZero ω) : RectBalanced ω := by
  have hdata : ∀ v : {ω : ArrowConfig 2 2 // ω.IceRule},
      twoSliceZeroData v.1 → RectBalanced (twoTorusArrowEquiv.symm v) := by
    decide
  have hb := hdata (twoTorusArrowEquiv ω) h
  simpa using hb

/-- Every second-slice state is balanced. -/
theorem balanced_of_twoSliceOne (ω : RectIceEnvironment 2 2)
    (h : twoSliceOne ω) : RectBalanced ω := by
  have hdata : ∀ v : {ω : ArrowConfig 2 2 // ω.IceRule},
      twoSliceOneData v.1 → RectBalanced (twoTorusArrowEquiv.symm v) := by
    decide
  have hb := hdata (twoTorusArrowEquiv ω) h
  simpa using hb

/-- Every balanced state belongs to at least one explicit slice. -/
theorem twoSliceZero_or_twoSliceOne_of_balanced
    (ω : RectIceEnvironment 2 2) (h : RectBalanced ω) :
    twoSliceZero ω ∨ twoSliceOne ω := by
  have hdata : ∀ v : {ω : ArrowConfig 2 2 // ω.IceRule},
      RectBalanced (twoTorusArrowEquiv.symm v) →
        twoSliceZeroData v.1 ∨ twoSliceOneData v.1 := by
    decide
  have hb : RectBalanced (twoTorusArrowEquiv.symm (twoTorusArrowEquiv ω)) := by
    simpa using h
  exact hdata (twoTorusArrowEquiv ω) hb

/-- The two explicit slices have no common state. -/
theorem not_twoSliceOne_of_twoSliceZero (ω : RectIceEnvironment 2 2)
    (h : twoSliceZero ω) : ¬ twoSliceOne ω := by
  have hdata : ∀ v : {ω : ArrowConfig 2 2 // ω.IceRule},
      twoSliceZeroData v.1 → ¬ twoSliceOneData v.1 := by
    decide
  exact hdata (twoTorusArrowEquiv ω) h

/-- The two proposed slices, followed by empty slices. -/
def sharpTwoSlices : ℕ → Set (RectIceEnvironment 2 2)
  | 0 => {ω | twoSliceZero ω}
  | 1 => {ω | twoSliceOne ω}
  | _ => ∅

/-- Zero simplification for the explicit slice family. -/
@[simp] theorem sharpTwoSlices_zero :
    sharpTwoSlices 0 = {ω | twoSliceZero ω} := rfl

/-- One simplification for the explicit slice family. -/
@[simp] theorem sharpTwoSlices_one :
    sharpTwoSlices 1 = {ω | twoSliceOne ω} := rfl

/-- Every member of the explicit slice family is balanced. -/
theorem sharpTwoSlices_subset_balanced :
    ∀ n, sharpTwoSlices n ⊆ {ω | RectBalanced ω} := by
  intro n ω hω
  match n with
  | 0 => exact balanced_of_twoSliceZero ω hω
  | 1 => exact balanced_of_twoSliceOne ω hω
  | _ + 2 => simp [sharpTwoSlices] at hω

/-- The union of the first two explicit slices is exactly balancedness. -/
theorem sliceUnion_sharpTwoSlices_two :
    sliceUnion sharpTwoSlices 2 = {ω | RectBalanced ω} := by
  ext ω
  constructor
  · intro h
    exact sliceUnion_subset sharpTwoSlices_subset_balanced 2 h
  · intro h
    rcases twoSliceZero_or_twoSliceOne_of_balanced ω h with hz | ho
    · exact mem_sliceUnion_of_lt (S := sharpTwoSlices) (n := 2) (k := 0)
        (by omega) (show ω ∈ sharpTwoSlices 0 from hz)
    · exact mem_sliceUnion_of_lt (S := sharpTwoSlices) (n := 2) (k := 1)
        (by omega) (show ω ∈ sharpTwoSlices 1 from ho)

/-- Before the second explicit slice, exactly the first slice has failed. -/
theorem sliceUnion_sharpTwoSlices_one :
    sliceUnion sharpTwoSlices 1 = {ω | twoSliceZero ω} := by
  rw [show 1 = 0 + 1 by omega, sliceUnion_succ, sliceUnion_zero,
    sharpTwoSlices_zero, Set.empty_union]

/-- Real probabilities under the native rectangular uniform law as literal
cardinality ratios. -/
theorem rectUniformMeasure_real_apply_card_two
    (s : Set (RectIceEnvironment 2 2)) [Fintype s] :
    (rectUniformMeasure 2 2).real s =
      (Fintype.card s : ℝ) / Fintype.card (RectIceEnvironment 2 2) := by
  classical
  rw [Measure.real_def, rectUniformMeasure_apply]
  simp

/-- The first explicit slice has actual probability `6/18 = 1/3`. -/
theorem twoSliceZero_real_probability :
    (rectUniformMeasure 2 2).real {ω | twoSliceZero ω} = 1 / 3 := by
  rw [rectUniformMeasure_real_apply_card_two]
  change (Fintype.card {ω : RectIceEnvironment 2 2 // twoSliceZero ω} : ℝ) /
    Fintype.card (RectIceEnvironment 2 2) = 1 / 3
  rw [card_twoSliceZero,
    OrderedBalancedSliceEstimate.Client.card_rectIceEnvironment_two]
  norm_num

/-- The second explicit slice has actual probability `4/18 = 2/9`. -/
theorem twoSliceOne_real_probability :
    (rectUniformMeasure 2 2).real {ω | twoSliceOne ω} = 2 / 9 := by
  rw [rectUniformMeasure_real_apply_card_two]
  change (Fintype.card {ω : RectIceEnvironment 2 2 // twoSliceOne ω} : ℝ) /
    Fintype.card (RectIceEnvironment 2 2) = 2 / 9
  rw [card_twoSliceOne,
    OrderedBalancedSliceEstimate.Client.card_rectIceEnvironment_two]
  norm_num

/-- The complement of the first slice has mass `2/3`. -/
theorem twoSliceZero_complement_real_probability :
    (rectUniformMeasure 2 2).real {ω | twoSliceZero ω}ᶜ = 2 / 3 := by
  rw [measureReal_compl (show MeasurableSet {ω | twoSliceZero ω} from trivial),
    twoSliceZero_real_probability, probReal_univ]
  norm_num

/-- The second slice is contained in the first slice's complement. -/
theorem twoSliceOne_subset_zero_complement :
    {ω | twoSliceOne ω} ⊆ ({ω | twoSliceZero ω}ᶜ :
      Set (RectIceEnvironment 2 2)) := by
  intro ω hω hz
  exact not_twoSliceOne_of_twoSliceZero ω hz hω

/-- Its intersection with the first complement is therefore itself. -/
theorem zeroComplement_inter_twoSliceOne :
    ({ω | twoSliceZero ω}ᶜ : Set (RectIceEnvironment 2 2)) ∩
      {ω | twoSliceOne ω} = {ω | twoSliceOne ω} := by
  rw [Set.inter_eq_right]
  exact twoSliceOne_subset_zero_complement

/-- Both attempted conditional success probabilities are exactly `1/3`. -/
theorem sharpTwoSlices_conditional_probability :
    ∀ k < 2,
      ((rectUniformMeasure 2 2)[|(sliceUnion sharpTwoSlices k)ᶜ]).real
        (sharpTwoSlices k) = 1 / 3 := by
  intro k hk
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · rw [sliceUnion_zero, Set.compl_empty, ProbabilityTheory.cond_univ,
      sharpTwoSlices_zero, twoSliceZero_real_probability]
  · rw [sliceUnion_sharpTwoSlices_one, sharpTwoSlices_one,
      NativeWindingConditioningDefect.measureReal_cond_apply
        (rectUniformMeasure 2 2)
        (show MeasurableSet ({ω | twoSliceZero ω}ᶜ : Set _) from trivial),
      zeroComplement_inter_twoSliceOne, twoSliceOne_real_probability,
      twoSliceZero_complement_real_probability]
    norm_num

/-- The same two probabilities as inequalities, for the generic slice estimate. -/
theorem sharpTwoSlices_cond_floor :
    ∀ k < 2, (1 / 3 : ℝ) ≤
      ((rectUniformMeasure 2 2)[|(sliceUnion sharpTwoSlices k)ᶜ]).real
        (sharpTwoSlices k) := by
  intro k hk
  rw [sharpTwoSlices_conditional_probability k hk]

/-- **Universal finite-volume upper bound.** No native two-slice family
contained in balancedness can certify a common conditional floor above `1/3`. -/
theorem twoTorus_common_twoSlice_floor_le_one_third
    (S : ℕ → Set (RectIceEnvironment 2 2)) {ε : ℝ} (hε1 : ε ≤ 1)
    (hsub : ∀ n, S n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ k < 2, ε ≤
      ((rectUniformMeasure 2 2)[|(sliceUnion S k)ᶜ]).real (S k)) :
    ε ≤ 1 / 3 := by
  have h := one_sub_pow_le_rectBalancedProbability 2 2 S hε1 hsub 2 hcond
  rw [OrderedBalancedSliceEstimate.Client.rectBalancedProbability_two] at h
  nlinarith [sq_nonneg (1 - ε)]

/-- Consequently the proposed size-uniform native slice-floor gate, if it is
satisfied at every rectangular size, has parameter at most `1/3` already on
its actual side-two cell.  This is a finite necessary condition only. -/
theorem uniform_native_slice_floor_le_one_third
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    ε ≤ 1 / 3 := by
  exact twoTorus_common_twoSlice_floor_le_one_third
    (S 1 1) hε1 (hsub 1 1) (hcond 1 1)

/-- The explicit family makes the generic slice-product lower bound exactly
the actual balanced probability `5/9`. -/
theorem sharpTwoSlices_product_bound_eq_actual :
    1 - (1 - 1 / 3 : ℝ) ^ 2 = rectBalancedProbability 2 2 := by
  rw [OrderedBalancedSliceEstimate.Client.rectBalancedProbability_two]
  norm_num

/-- The general estimate applied to the explicit family therefore returns the
literal actual value `5/9`, rather than merely a positive lower bound. -/
theorem sharpTwoSlices_product_bound_application :
    (5 / 9 : ℝ) ≤ rectBalancedProbability 2 2 := by
  have h := one_sub_pow_le_rectBalancedProbability 2 2 sharpTwoSlices
    (ε := 1 / 3) (by norm_num) sharpTwoSlices_subset_balanced 2
    (fun k hk => (sharpTwoSlices_conditional_probability k hk).ge)
  norm_num at h ⊢
  exact h

end

end SquareIce.TorusLimit.NativeBalancedSliceSharpTwo
