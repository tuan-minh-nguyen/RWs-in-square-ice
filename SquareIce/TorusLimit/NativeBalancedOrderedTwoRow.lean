import SquareIce.TorusLimit.NativeBalancedTwoRowProbability

/-!
# Nonempty ordered slices on the native two-row square-ice tori

The first-change slices below use the actual rectangular configurations and
uniform law. Their failed-prefix counts are obtained from the balanced-data
trace formula and one forced-equal-edge contraction. The resulting uniform
conditional floor is `1/9`; the terminal constant-cycle conditional
probability is `1/2`. This fixed-transverse result does not construct the
size-uniform-in-both-directions floor, a rectangular limit, or a plane law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedOrderedTwoRow

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.TorusLimit.NativeBalancedTwoRowExact

noncomputable section

/-- Balancedness is finitely decidable on the native rectangular state space. -/
instance decidableRectBalanced {M L : ℕ} [NeZero M] [NeZero L]
    (ω : RectIceEnvironment M L) : Decidable (RectBalanced ω) := by
  unfold RectBalanced
  infer_instance

/-- Cardinality of a subset of the native finite rectangular carrier, using
one fixed classical enumeration. -/
noncomputable def stateCard (n : ℕ) (s : Set (RectIceEnvironment (n + 1) 2)) : ℕ :=
  @Fintype.card s (Fintype.ofFinite s)

/-- The fixed subset cardinality agrees with any other finite enumeration. -/
theorem stateCard_eq_fintype_card {n : ℕ} (s : Set (RectIceEnvironment (n + 1) 2))
    [Fintype s] : stateCard n s = Fintype.card s :=
  @Fintype.card_congr s s (Fintype.ofFinite s) inferInstance (Equiv.refl s)

/-- The transfer weight of a Boolean horizontal cycle. -/
def cycleWeight {N : ℕ} (h : Fin N → Bool) : ℕ :=
  ∏ a : Fin N, twoRowTransfer (h (prv a)) (h a)

/-- Weight of all balanced data whose horizontal cycle satisfies `P`. -/
def balancedWeight {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] : ℕ :=
  ∑ h : Fin N → Bool, if P h then cycleWeight h else 0

/-- Equality of all horizontal bits at positions at most `j`. -/
def EqualPrefix {N : ℕ} [NeZero N] (h : Fin N → Bool) (j : ℕ) : Prop :=
  ∀ i : Fin N, i.1 ≤ j → h i = h 0

/-- Decidable finite checking of the prefix predicate. -/
instance decidableEqualPrefix {N : ℕ} [NeZero N] (h : Fin N → Bool) (j : ℕ) :
    Decidable (EqualPrefix h j) := by
  unfold EqualPrefix
  infer_instance

/-- The cardinality of balanced data on a prescribed cycle predicate is its
explicit transfer weight. -/
theorem card_balancedData_subtype {N : ℕ} (P : (Fin N → Bool) → Prop)
    [DecidablePred P] :
    Fintype.card {d : BalancedData N // P d.1} = balancedWeight P := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv
    (fun h : Fin N → Bool =>
      (a : Fin N) → BalancedVertical (h (prv a)) (h a)) P),
    Fintype.card_sigma]
  rw [balancedWeight]
  unfold cycleWeight twoRowTransfer
  simp only [Fintype.card_pi]
  simp_rw [card_balancedVertical]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact x.2
  · intro x hx y hy he
    exact Subtype.ext he
  · intro b hb
    have hbP : P b := by simpa using hb
    exact ⟨⟨b, hbP⟩, Finset.mem_univ _, rfl⟩
  · intro x hx
    rfl

/-- A nonempty successor-prefix condition on `Fin.cons a x` is equality at
zero together with the preceding prefix condition on `x`. -/
theorem equalPrefix_cons_succ {n j : ℕ} (a : Bool) (x : Fin (n + 1) → Bool) :
    EqualPrefix (Fin.cons a x) (j + 1) ↔ x 0 = a ∧ EqualPrefix x j := by
  constructor
  · intro h
    have h0 : x 0 = a := by
      have := h 1 (by simp)
      simpa using this
    refine ⟨h0, ?_⟩
    intro i hi
    have hx := h i.succ (by simpa using Nat.succ_le_succ hi)
    rw [h0]
    simpa using hx
  · rintro ⟨h0, h⟩ i
    refine Fin.cases (motive := fun i : Fin (n + 2) =>
      i.1 ≤ j + 1 → (Fin.cons a x : Fin (n + 2) → Bool) i =
        (Fin.cons a x : Fin (n + 2) → Bool) 0) ?_ ?_ i
    · simp
    · intro k hi
      have hk : k.1 ≤ j := by
        change k.1 + 1 ≤ j + 1 at hi
        exact Nat.succ_le_succ_iff.mp hi
      simp only [Fin.cons_succ, Fin.cons_zero]
      rw [h k hk, h0]

/-- Contracting the forced first equal edge multiplies the remaining cyclic
weight by exactly two. -/
theorem cycleWeight_cons_of_eq {n : ℕ} (a : Bool) (x : Fin (n + 1) → Bool)
    (hx : x 0 = a) :
    cycleWeight (Fin.cons a x) = 2 * cycleWeight x := by
  unfold cycleWeight
  rw [prod_prv_eq_prod_nxt_nat twoRowTransfer (Fin.cons a x),
    prod_prv_eq_prod_nxt_nat twoRowTransfer x, Fin.prod_univ_succ]
  simp only [finRotate_apply_zero, Fin.cons_zero, Fin.cons_succ]
  rw [← hx]
  simp only [twoRowTransfer]
  have hone : (@Fin.cons (n + 1) (fun _ : Fin (n + 2) => Bool) (x 0) x)
      (1 : Fin (n + 2)) = x 0 := by
    change x 0 = x 0
    rfl
  rw [hone, if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  refine Fin.lastCases ?_ ?_ i
  · have hrot : finRotate (n + 2) (Fin.last n).succ = 0 := by
      change finRotate (n + 2) (Fin.last (n + 1)) = 0
      exact finRotate_last
    rw [hrot]
    simp only [Fin.cons_zero, finRotate_last, hx]
  · intro k
    have hr1 : finRotate (n + 2) k.succ.castSucc = k.succ.succ :=
      nxt_castSucc k.succ
    have hr2 : finRotate (n + 1) k.castSucc = k.succ := nxt_castSucc k
    rw [show k.castSucc.succ = k.succ.castSucc from rfl, hr1, hr2]
    simp only [Fin.cons_succ]

/-- One forced equal edge gives the exact failed-prefix recursion. -/
theorem balancedWeight_equalPrefix_succ {n j : ℕ} :
    balancedWeight (fun h : Fin (n + 2) → Bool => EqualPrefix h (j + 1)) =
      2 * balancedWeight (fun h : Fin (n + 1) → Bool => EqualPrefix h j) := by
  classical
  unfold balancedWeight
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ a : Bool, ∑ x : Fin (n + 1) → Bool,
    if EqualPrefix (Fin.cons a x) (j + 1) then cycleWeight (Fin.cons a x) else 0) =
      2 * ∑ x : Fin (n + 1) → Bool, if EqualPrefix x j then cycleWeight x else 0
  have hterm (a : Bool) (x : Fin (n + 1) → Bool) :
      (if EqualPrefix (Fin.cons a x) (j + 1) then
        cycleWeight (Fin.cons a x) else 0) =
      if x 0 = a then (if EqualPrefix x j then 2 * cycleWeight x else 0) else 0 := by
    simp only [equalPrefix_cons_succ]
    by_cases hx : x 0 = a
    · rw [cycleWeight_cons_of_eq a x hx]
      by_cases hp : EqualPrefix x j <;> simp [hx, hp]
    · simp [hx]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : EqualPrefix x j <;> simp [hp]


/-- The zero-edge prefix condition is automatic. -/
theorem equalPrefix_zero {N : ℕ} [NeZero N] (h : Fin N → Bool) : EqualPrefix h 0 := by
  intro i hi
  have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
  subst i
  rfl

/-- The failed-prefix weight at zero is exactly the existing transfer trace. -/
theorem balancedWeight_equalPrefix_zero {N : ℕ} [NeZero N] :
    balancedWeight (fun h : Fin N → Bool => EqualPrefix h 0) = 3 ^ N + 1 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [balancedWeight, equalPrefix_zero, if_true]
  calc
    (∑ h : Fin (n + 1) → Bool, cycleWeight h) = Fintype.card (BalancedData (n + 1)) := by
      rw [card_balancedData]
      rfl
    _ = Matrix.trace (twoRowTransfer ^ (n + 1)) := card_balancedData_eq_trace n
    _ = 3 ^ (n + 1) + 1 := trace_twoRowTransfer_pow (n + 1)

/-- Closed form for every failed-prefix weight, with no truncated exponent in
its intended range. -/
theorem balancedWeight_equalPrefix {n j : ℕ} (hj : j ≤ n) :
    balancedWeight (fun h : Fin (n + 1) → Bool => EqualPrefix h j) =
      2 ^ j * (3 ^ (n + 1 - j) + 1) := by
  induction j generalizing n with
  | zero =>
      simpa using balancedWeight_equalPrefix_zero (N := n + 1)
  | succ j ih =>
      cases n with
      | zero => omega
      | succ n =>
          rw [balancedWeight_equalPrefix_succ, ih (by omega)]
          have he : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
          rw [he, pow_succ]
          ring


/-- A first change after `j` forced-equal edges. The explicit side proof keeps
both compared positions inside the actual positive cycle. -/
def FirstChangeAt {N : ℕ} [NeZero N] (h : Fin N → Bool) (j : ℕ)
    (hj : j + 1 < N) : Prop :=
  EqualPrefix h j ∧ h ⟨j + 1, hj⟩ ≠ h ⟨j, Nat.lt_of_succ_lt hj⟩

/-- Decidable finite checking of a first-change predicate. -/
instance decidableFirstChangeAt {N : ℕ} [NeZero N] (h : Fin N → Bool) (j : ℕ)
    (hj : j + 1 < N) : Decidable (FirstChangeAt h j hj) := by
  unfold FirstChangeAt
  infer_instance

/-- Adding one site to a prefix is equivalent to retaining the old prefix and
requiring the next bit to equal the initial bit. -/
theorem equalPrefix_succ_iff {N : ℕ} [NeZero N] (h : Fin N → Bool) (j : ℕ)
    (hj : j + 1 < N) :
    EqualPrefix h (j + 1) ↔
      EqualPrefix h j ∧ h ⟨j + 1, hj⟩ = h 0 := by
  constructor
  · intro hs
    refine ⟨fun i hi => hs i (hi.trans (Nat.le_succ j)), hs ⟨j + 1, hj⟩ (by simp)⟩
  · rintro ⟨hp, hn⟩ i hi
    by_cases hij : i.1 ≤ j
    · exact hp i hij
    · have hiv : i.1 = j + 1 := by omega
      have hii : i = ⟨j + 1, hj⟩ := Fin.ext hiv
      simpa [hii] using hn

/-- A prefix is exactly the disjoint union of its extension and the first
change at the new edge. -/
theorem equalPrefix_iff_succ_or_firstChangeAt {N : ℕ} [NeZero N]
    (h : Fin N → Bool) (j : ℕ) (hj : j + 1 < N) :
    EqualPrefix h j ↔ EqualPrefix h (j + 1) ∨ FirstChangeAt h j hj := by
  have hs := equalPrefix_succ_iff h j hj
  constructor
  · intro hp
    have hj0 : h ⟨j, Nat.lt_of_succ_lt hj⟩ = h 0 := hp ⟨j, Nat.lt_of_succ_lt hj⟩ (by simp)
    by_cases hn : h ⟨j + 1, hj⟩ = h 0
    · exact Or.inl (hs.2 ⟨hp, hn⟩)
    · exact Or.inr ⟨hp, by simpa [hj0] using hn⟩
  · rintro (hs | hc)
    · intro i hi
      exact hs i (hi.trans (Nat.le_succ j))
    · exact hc.1

/-- The extension and first-change events are disjoint. -/
theorem not_equalPrefix_succ_and_firstChangeAt {N : ℕ} [NeZero N]
    (h : Fin N → Bool) (j : ℕ) (hj : j + 1 < N) :
    ¬ (EqualPrefix h (j + 1) ∧ FirstChangeAt h j hj) := by
  rintro ⟨hs, hp, hne⟩
  have he := (equalPrefix_succ_iff h j hj).1 hs
  have hj0 := hp ⟨j, Nat.lt_of_succ_lt hj⟩ (by simp)
  exact hne (he.2.trans hj0.symm)

/-- Weight of a disjoint binary partition of cycle predicates. -/
theorem balancedWeight_partition {N : ℕ} (P Q R : (Fin N → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hpqr : ∀ h, P h ↔ Q h ∨ R h) (hqr : ∀ h, ¬ (Q h ∧ R h)) :
    balancedWeight P = balancedWeight Q + balancedWeight R := by
  classical
  unfold balancedWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hq : Q h <;> by_cases hr : R h <;>
    simp_all [hpqr h]

/-- Exact first-change weight. -/
theorem balancedWeight_firstChangeAt {n j : ℕ} (hj : j < n) :
    balancedWeight (fun h : Fin (n + 1) → Bool =>
      FirstChangeAt h j (Nat.add_lt_add_right hj 1)) =
      2 ^ j * (3 ^ (n - j) - 1) := by
  let hjN : j + 1 < n + 1 := Nat.add_lt_add_right hj 1
  have hpart := balancedWeight_partition
    (fun h : Fin (n + 1) → Bool => EqualPrefix h j)
    (fun h => EqualPrefix h (j + 1))
    (fun h => FirstChangeAt h j hjN)
    (fun h => equalPrefix_iff_succ_or_firstChangeAt h j hjN)
    (fun h => not_equalPrefix_succ_and_firstChangeAt h j hjN)
  rw [balancedWeight_equalPrefix (Nat.le_of_lt hj),
    balancedWeight_equalPrefix (Nat.succ_le_of_lt hj)] at hpart
  have he₁ : n + 1 - j = n - j + 1 := by omega
  have he₂ : n + 1 - (j + 1) = n - j := by omega
  rw [he₁, he₂, pow_succ, pow_succ] at hpart
  let A := 3 ^ (n - j)
  have hA : 1 ≤ A := by dsimp [A]; exact Nat.one_le_pow _ _ (by norm_num)
  have hsum : (2 ^ j * (A - 1)) + (2 ^ j * 2 * (A + 1)) =
      2 ^ j * (A * 3 + 1) := by
    calc
      (2 ^ j * (A - 1)) + (2 ^ j * 2 * (A + 1)) =
          2 ^ j * ((A - 1) + 2 * (A + 1)) := by ring
      _ = 2 ^ j * (A * 3 + 1) := by
        congr 1
        omega
  apply Nat.add_left_cancel (n := 2 ^ j * 2 * (A + 1))
  change (2 ^ j * 2 * (A + 1)) +
      balancedWeight (fun h : Fin (n + 1) → Bool => FirstChangeAt h j hjN) = _
  calc
    (2 ^ j * 2 * (A + 1)) +
        balancedWeight (fun h : Fin (n + 1) → Bool => FirstChangeAt h j hjN) =
        2 ^ j * (A * 3 + 1) := hpart.symm
    _ = (2 ^ j * (A - 1)) + (2 ^ j * 2 * (A + 1)) := hsum.symm
    _ = (2 ^ j * 2 * (A + 1)) + (2 ^ j * (A - 1)) := Nat.add_comm _ _


/-- The top horizontal Boolean field of a native rectangular state. -/
def horizontalBit {n : ℕ} (ω : RectIceEnvironment (n + 1) 2) :
    Fin (n + 1) → Bool := fun a => (rectToArrowConfig ω.1).horiz (a, 0)

/-- The existing chain of exact equivalences from native balanced rectangular
states to their horizontal cycles and independent vertical choices. -/
def rootBalancedDataEquiv (n : ℕ) :
    RectBalancedEnvironment (n + 1) 2 ≃ BalancedData (n + 1) :=
  (rectBalancedEnvironmentArrowEquiv n).trans (balancedDataEquiv (n + 1))

/-- Balanced states satisfying an arbitrary horizontal-cycle predicate. -/
def balancedPredicateSet {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) :
    Set (RectIceEnvironment (n + 1) 2) :=
  {ω | RectBalanced ω ∧ P (horizontalBit ω)}

/-- Cardinality of any balanced horizontal-cycle predicate on the actual
rectangular carrier. -/
theorem card_balancedPredicateSet {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop)
    [DecidablePred P] :
    stateCard n (balancedPredicateSet P) = balancedWeight P := by
  classical
  let _ : Fintype (balancedPredicateSet P) := Subtype.fintype _
  rw [stateCard_eq_fintype_card]
  let e₁ : balancedPredicateSet P ≃
      {ω : RectBalancedEnvironment (n + 1) 2 // P (horizontalBit ω.1)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  let e₂ : {ω : RectBalancedEnvironment (n + 1) 2 // P (horizontalBit ω.1)} ≃
      {d : BalancedData (n + 1) // P d.1} :=
    Equiv.subtypeEquiv (rootBalancedDataEquiv n) (fun _ => Iff.rfl)
  calc
    Fintype.card (balancedPredicateSet P) =
        Fintype.card {d : BalancedData (n + 1) // P d.1} :=
      Fintype.card_congr (e₁.trans e₂)
    _ = balancedWeight P := card_balancedData_subtype P

/-- The unbalanced complement has exactly its previously enumerated mass. -/
theorem card_not_rectBalanced (n : ℕ) :
    stateCard n {ω | ¬ RectBalanced ω} = 2 ^ (n + 2) := by
  classical
  let _ : Fintype {ω : RectIceEnvironment (n + 1) 2 // ¬ RectBalanced ω} :=
    Subtype.fintype _
  rw [stateCard_eq_fintype_card]
  change Fintype.card {ω : RectIceEnvironment (n + 1) 2 // ¬ RectBalanced ω} = _
  have hb : Fintype.card {ω : RectIceEnvironment (n + 1) 2 // RectBalanced ω} =
      3 ^ (n + 1) + 1 := by
    calc
      Fintype.card {ω : RectIceEnvironment (n + 1) 2 // RectBalanced ω} =
          Fintype.card (RectBalancedEnvironment (n + 1) 2) :=
        Fintype.card_congr (Equiv.refl _)
      _ = 3 ^ (n + 1) + 1 := card_rectBalancedEnvironment_twoRow n
  rw [Fintype.card_subtype_compl, card_rectIceEnvironment_twoRow, hb,
    show 3 ^ (n + 1) + 2 ^ (n + 2) + 1 = (3 ^ (n + 1) + 1) + 2 ^ (n + 2) by ring,
    Nat.add_sub_cancel_left]

/-- Exact failed-prefix cardinality on the native carrier. -/
theorem card_balancedPredicateSet_equalPrefix {n j : ℕ} (hj : j ≤ n) :
    stateCard n (balancedPredicateSet
      (fun h : Fin (n + 1) → Bool => EqualPrefix h j)) =
      2 ^ j * (3 ^ (n + 1 - j) + 1) := by
  classical
  rw [card_balancedPredicateSet, balancedWeight_equalPrefix hj]

/-- Exact first-change cardinality on the native carrier. -/
theorem card_balancedPredicateSet_firstChangeAt {n j : ℕ} (hj : j < n) :
    stateCard n (balancedPredicateSet
      (fun h : Fin (n + 1) → Bool => FirstChangeAt h j (Nat.add_lt_add_right hj 1))) =
      2 ^ j * (3 ^ (n - j) - 1) := by
  classical
  rw [card_balancedPredicateSet, balancedWeight_firstChangeAt hj]

/-- Nonempty native slices: locate the first changed linear edge, and use all
constant horizontal cycles at the terminal index. Indices beyond the terminal
repeat the terminal event, so no degenerate empty tail is used. -/
def orderedSlices (n j : ℕ) : Set (RectIceEnvironment (n + 1) 2) :=
  if hj : j < n then
    balancedPredicateSet (fun h : Fin (n + 1) → Bool =>
      FirstChangeAt h j (Nat.add_lt_add_right hj 1))
  else balancedPredicateSet (fun h => EqualPrefix h n)

/-- Every ordered slice is contained in the native balanced sector. -/
theorem orderedSlices_subset_balanced (n j : ℕ) :
    orderedSlices n j ⊆ {ω | RectBalanced ω} := by
  classical
  intro ω hω
  unfold orderedSlices at hω
  split at hω <;> exact hω.1

/-- Every active first-change slice has positive cardinality. -/
theorem card_orderedSlices_pos_of_lt {n j : ℕ} (hj : j < n) :
    0 < stateCard n (orderedSlices n j) := by
  classical
  rw [show orderedSlices n j = balancedPredicateSet
      (fun h : Fin (n + 1) → Bool => FirstChangeAt h j (Nat.add_lt_add_right hj 1)) by
    simp [orderedSlices, hj], card_balancedPredicateSet_firstChangeAt hj]
  have hr : 1 ≤ 3 ^ (n - j) - 1 := by
    have h3 : 3 ≤ 3 ^ (n - j) := by
      obtain ⟨r, hr⟩ : ∃ r, n - j = r + 1 := ⟨n - j - 1, by omega⟩
      rw [hr, pow_succ]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  positivity

/-- The terminal constant-cycle slice has positive cardinality `2^(n+2)`. -/
theorem card_orderedSlices_terminal {n : ℕ} :
    stateCard n (orderedSlices n n) = 2 ^ (n + 2) := by
  classical
  rw [show orderedSlices n n = balancedPredicateSet
      (fun h : Fin (n + 1) → Bool => EqualPrefix h n) by
    simp [orderedSlices], card_balancedPredicateSet_equalPrefix (Nat.le_refl n)]
  have he : n + 1 - n = 1 := by omega
  rw [he]
  norm_num [pow_succ, pow_add]
  ring


/-- A balanced state outside all earlier slices has the required unchanged
prefix. The proof is induction on the number of inspected linear edges. -/
theorem equalPrefix_of_not_mem_sliceUnion {n j : ℕ} (hj : j ≤ n)
    (ω : RectIceEnvironment (n + 1) 2) (hb : RectBalanced ω)
    (hnot : ω ∉ sliceUnion (orderedSlices n) j) :
    EqualPrefix (horizontalBit ω) j := by
  induction j with
  | zero => exact equalPrefix_zero _
  | succ j ih =>
      have hprev : ω ∉ sliceUnion (orderedSlices n) j := by
        intro hm
        apply hnot
        rw [sliceUnion_succ]
        exact Set.mem_union_left _ hm
      have hp : EqualPrefix (horizontalBit ω) j := ih (by omega) hprev
      have hjN : j + 1 < n + 1 := Nat.add_lt_add_right (show j < n by omega) 1
      rcases (equalPrefix_iff_succ_or_firstChangeAt (horizontalBit ω) j hjN).1 hp with
        hs | hc
      · exact hs
      · exfalso
        apply hnot
        apply mem_sliceUnion_of_lt (k := j) (Nat.lt_succ_self j)
        simp only [orderedSlices, dif_pos (show j < n by omega)]
        exact ⟨hb, hc⟩

/-- An unchanged prefix excludes every strictly earlier first-change slice. -/
theorem not_mem_sliceUnion_of_equalPrefix {n j : ℕ} (hj : j ≤ n)
    (ω : RectIceEnvironment (n + 1) 2) (hp : EqualPrefix (horizontalBit ω) j) :
    ω ∉ sliceUnion (orderedSlices n) j := by
  intro hm
  simp only [sliceUnion, Set.mem_iUnion] at hm
  obtain ⟨k, hkj, hm⟩ := hm
  by_cases hkn : k < n
  · have hkN : k + 1 < n + 1 := Nat.add_lt_add_right hkn 1
    rw [show orderedSlices n k = balancedPredicateSet
        (fun h : Fin (n + 1) → Bool => FirstChangeAt h k hkN) by
      simp [orderedSlices, hkn]] at hm
    have hn0 := hp ⟨k + 1, hkN⟩ (by
      change k + 1 ≤ j
      omega)
    have hk0 := hp ⟨k, Nat.lt_of_succ_lt hkN⟩ (by
      change k ≤ j
      omega)
    exact hm.2.2 (hn0.trans hk0.symm)
  · omega

/-- Exact description of all earlier-failure events: the unbalanced sector,
together with balanced states having the unchanged prefix. -/
theorem compl_sliceUnion_orderedSlices {n j : ℕ} (hj : j ≤ n) :
    (sliceUnion (orderedSlices n) j)ᶜ =
      {ω | ¬ RectBalanced ω ∨ RectBalanced ω ∧ EqualPrefix (horizontalBit ω) j} := by
  ext ω
  constructor
  · intro hω
    by_cases hb : RectBalanced ω
    · exact Or.inr ⟨hb, equalPrefix_of_not_mem_sliceUnion hj ω hb hω⟩
    · exact Or.inl hb
  · intro hω hm
    rcases hω with hnb | ⟨hb, hp⟩
    · exact hnb (sliceUnion_subset (orderedSlices_subset_balanced n) j hm)
    · exact not_mem_sliceUnion_of_equalPrefix hj ω hp hm

/-- The current slice is contained in its own earlier-failure event. -/
theorem orderedSlice_subset_compl_sliceUnion {n j : ℕ} (hj : j ≤ n) :
    orderedSlices n j ⊆ (sliceUnion (orderedSlices n) j)ᶜ := by
  rw [compl_sliceUnion_orderedSlices hj]
  intro ω hω
  unfold orderedSlices at hω
  split at hω
  · exact Or.inr ⟨hω.1, hω.2.1⟩
  · rename_i hjn
    have hje : j = n := by omega
    subst j
    exact Or.inr ⟨hω.1, hω.2⟩

/-- Conditioning on all previous failures does not alter the current slice. -/
theorem compl_sliceUnion_inter_orderedSlice {n j : ℕ} (hj : j ≤ n) :
    (sliceUnion (orderedSlices n) j)ᶜ ∩ orderedSlices n j = orderedSlices n j := by
  rw [Set.inter_eq_right]
  exact orderedSlice_subset_compl_sliceUnion hj

/-- Every active ordered slice union is exactly the balanced sector by the
terminal index. -/
theorem sliceUnion_orderedSlices_terminal (n : ℕ) :
    sliceUnion (orderedSlices n) (n + 1) = {ω | RectBalanced ω} := by
  apply Set.eq_of_subset_of_subset
  · exact sliceUnion_subset (orderedSlices_subset_balanced n) (n + 1)
  · intro ω hb
    rw [sliceUnion_succ]
    by_cases hm : ω ∈ sliceUnion (orderedSlices n) n
    · exact Set.mem_union_left _ hm
    · have hp := equalPrefix_of_not_mem_sliceUnion (Nat.le_refl n) ω hb hm
      apply Set.mem_union_right
      rw [show orderedSlices n n = balancedPredicateSet
        (fun h : Fin (n + 1) → Bool => EqualPrefix h n) by simp [orderedSlices]]
      change RectBalanced ω ∧ EqualPrefix (horizontalBit ω) n
      exact ⟨hb, hp⟩


/-- Real probability of an actual rectangular subset, using the same fixed
enumerate-free cardinality convention as `stateCard`. -/
theorem rectUniformMeasure_real_stateCard (n : ℕ)
    (s : Set (RectIceEnvironment (n + 1) 2)) :
    (rectUniformMeasure (n + 1) 2).real s =
      (stateCard n s : ℝ) / Fintype.card (RectIceEnvironment (n + 1) 2) := by
  rw [Measure.real_def,
    @rectUniformMeasure_apply (n + 1) 2 _ _ s (Fintype.ofFinite s)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  rfl

/-- The conditioning set has positive total mass on the finite native law. -/
theorem rectUniformMeasure_total_real_pos (n : ℕ) :
    (0 : ℝ) < Fintype.card (RectIceEnvironment (n + 1) 2) := by
  rw [card_rectIceEnvironment_twoRow]
  positivity

/-- Exact real mass of the unbalanced-or-balanced-prefix event. -/
theorem rectUniformMeasure_prefixFailure_real {n j : ℕ} (hj : j ≤ n) :
    (rectUniformMeasure (n + 1) 2).real
      {ω | ¬ RectBalanced ω ∨ RectBalanced ω ∧ EqualPrefix (horizontalBit ω) j} =
    (((2 ^ (n + 2) + 2 ^ j * (3 ^ (n + 1 - j) + 1) : ℕ) : ℝ)) /
      Fintype.card (RectIceEnvironment (n + 1) 2) := by
  let U : Set (RectIceEnvironment (n + 1) 2) := {ω | ¬ RectBalanced ω}
  let P := balancedPredicateSet (fun h : Fin (n + 1) → Bool => EqualPrefix h j)
  have hd : Disjoint U P := by
    apply Set.disjoint_left.2
    intro ω hU hP
    exact hU hP.1
  have hset : {ω | ¬ RectBalanced ω ∨ RectBalanced ω ∧
      EqualPrefix (horizontalBit ω) j} = U ∪ P := by
    ext ω
    rfl
  rw [hset, measureReal_union hd (show MeasurableSet P from trivial),
    rectUniformMeasure_real_stateCard, rectUniformMeasure_real_stateCard,
    card_not_rectBalanced, card_balancedPredicateSet_equalPrefix hj]
  push_cast
  rw [← add_div]

/-- Exact conditional probability of an early first-change slice. -/
theorem orderedSlices_early_conditional {n j : ℕ} (hj : j < n) :
    ((rectUniformMeasure (n + 1) 2)[|(sliceUnion (orderedSlices n) j)ᶜ]).real
      (orderedSlices n j) =
    ((2 ^ j * (3 ^ (n - j) - 1) : ℕ) : ℝ) /
      ((2 ^ (n + 2) + 2 ^ j * (3 ^ (n + 1 - j) + 1) : ℕ) : ℝ) := by
  have hjn : j ≤ n := Nat.le_of_lt hj
  have hS : orderedSlices n j = balancedPredicateSet
      (fun h : Fin (n + 1) → Bool => FirstChangeAt h j (Nat.add_lt_add_right hj 1)) := by
    simp [orderedSlices, hj]
  rw [NativeWindingConditioningDefect.measureReal_cond_apply
      (rectUniformMeasure (n + 1) 2) (show MeasurableSet
        ((sliceUnion (orderedSlices n) j)ᶜ) from trivial),
    compl_sliceUnion_inter_orderedSlice hjn,
    compl_sliceUnion_orderedSlices hjn, hS]
  rw [rectUniformMeasure_prefixFailure_real hjn,
    rectUniformMeasure_real_stateCard, card_balancedPredicateSet_firstChangeAt hj]
  have hT : (Fintype.card (RectIceEnvironment (n + 1) 2) : ℝ) ≠ 0 :=
    ne_of_gt (rectUniformMeasure_total_real_pos n)
  have hD : (((2 ^ (n + 2) + 2 ^ j * (3 ^ (n + 1 - j) + 1) : ℕ) : ℝ)) ≠ 0 := by
    positivity
  field_simp

/-- Exact terminal conditional probability: constant balanced cycles have the
same cardinality as the unbalanced sector. -/
theorem orderedSlices_terminal_conditional (n : ℕ) :
    ((rectUniformMeasure (n + 1) 2)[|(sliceUnion (orderedSlices n) n)ᶜ]).real
      (orderedSlices n n) = 1 / 2 := by
  have hS : orderedSlices n n = balancedPredicateSet
      (fun h : Fin (n + 1) → Bool => EqualPrefix h n) := by
    simp [orderedSlices]
  rw [NativeWindingConditioningDefect.measureReal_cond_apply
      (rectUniformMeasure (n + 1) 2) (show MeasurableSet
        ((sliceUnion (orderedSlices n) n)ᶜ) from trivial),
    compl_sliceUnion_inter_orderedSlice (Nat.le_refl n),
    compl_sliceUnion_orderedSlices (Nat.le_refl n), hS]
  rw [rectUniformMeasure_prefixFailure_real (Nat.le_refl n),
    rectUniformMeasure_real_stateCard,
    card_balancedPredicateSet_equalPrefix (Nat.le_refl n)]
  have he : n + 1 - n = 1 := by omega
  rw [he]
  have hT : (Fintype.card (RectIceEnvironment (n + 1) 2) : ℝ) ≠ 0 :=
    ne_of_gt (rectUniformMeasure_total_real_pos n)
  have hD : (((2 ^ (n + 2) + 2 ^ n * (3 ^ 1 + 1) : ℕ) : ℝ)) ≠ 0 := by
    positivity
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring


/-- The elementary exponential inequality used at the smallest remaining
suffix, where equality holds. -/
theorem two_pow_add_two_add_five_le_three_pow_add_two (s : ℕ) :
    2 ^ (s + 2) + 5 ≤ 3 ^ (s + 2) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
      have htwo : 2 ^ (s + 1 + 2) = 2 * 2 ^ (s + 2) := by
        rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]
        ring
      have hthree : 3 ^ (s + 1 + 2) = 3 * 3 ^ (s + 2) := by
        rw [show s + 1 + 2 = (s + 2) + 1 by omega, pow_succ]
        ring
      rw [htwo, hthree]
      nlinarith [Nat.zero_le (2 ^ (s + 2)), Nat.zero_le (3 ^ (s + 2))]

/-- Shifted form with an arbitrary positive suffix length. -/
theorem two_pow_succ_add_five_le_three_pow_succ {r : ℕ} (hr : 0 < r) :
    2 ^ (r + 1) + 5 ≤ 3 ^ (r + 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simpa [Nat.succ_eq_add_one, Nat.add_assoc] using
    two_pow_add_two_add_five_le_three_pow_add_two s

/-- Nine times the early-slice numerator majorizes its complete conditioning
mass, including the unbalanced configurations. -/
theorem early_denominator_le_nine_mul {n j : ℕ} (hj : j < n) :
    2 ^ (n + 2) + 2 ^ j * (3 ^ (n + 1 - j) + 1) ≤
      9 * (2 ^ j * (3 ^ (n - j) - 1)) := by
  obtain ⟨r, hr⟩ : ∃ r, n = j + r := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
  subst n
  have hr0 : 0 < r := by omega
  have he₁ : j + r + 1 - j = r + 1 := by omega
  have he₂ : j + r - j = r := by omega
  have hU : 2 ^ (j + r + 2) = 2 ^ j * 2 ^ (r + 2) := by
    rw [show j + r + 2 = j + (r + 2) by omega, pow_add]
  have hp := two_pow_succ_add_five_le_three_pow_succ hr0
  have hb : 2 ^ (r + 2) + (3 ^ (r + 1) + 1) ≤ 9 * (3 ^ r - 1) := by
    have hA : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
    norm_num [pow_succ, pow_add] at hp ⊢
    omega
  rw [he₁, he₂, hU]
  calc
    2 ^ j * 2 ^ (r + 2) + 2 ^ j * (3 ^ (r + 1) + 1) =
        2 ^ j * (2 ^ (r + 2) + (3 ^ (r + 1) + 1)) := by ring
    _ ≤ 2 ^ j * (9 * (3 ^ r - 1)) := Nat.mul_le_mul_left _ hb
    _ = 9 * (2 ^ j * (3 ^ r - 1)) := by ring

/-- The sharp uniform floor for every active early slice. -/
theorem one_ninth_le_orderedSlices_early_conditional {n j : ℕ} (hj : j < n) :
    (1 / 9 : ℝ) ≤
      ((rectUniformMeasure (n + 1) 2)[|(sliceUnion (orderedSlices n) j)ᶜ]).real
        (orderedSlices n j) := by
  rw [orderedSlices_early_conditional hj]
  have hD : (0 : ℝ) <
      ((2 ^ (n + 2) + 2 ^ j * (3 ^ (n + 1 - j) + 1) : ℕ) : ℝ) := by
    positivity
  apply (le_div_iff₀ hD).2
  have hb : (((2 ^ (n + 2) + 2 ^ j * (3 ^ (n + 1 - j) + 1) : ℕ) : ℝ)) ≤
      9 * ((2 ^ j * (3 ^ (n - j) - 1) : ℕ) : ℝ) := by
    exact_mod_cast early_denominator_le_nine_mul hj
  nlinarith

/-- The explicit `1/9` lower bound holds at every active index, including the
terminal constant-cycle slice. -/
theorem orderedSlices_conditional_floor (n : ℕ) (j : ℕ) (hj : j < n + 1) :
    (1 / 9 : ℝ) ≤
      ((rectUniformMeasure (n + 1) 2)[|(sliceUnion (orderedSlices n) j)ᶜ]).real
        (orderedSlices n j) := by
  by_cases hjn : j < n
  · exact one_ninth_le_orderedSlices_early_conditional hjn
  · have hje : j = n := by omega
    subst j
    rw [orderedSlices_terminal_conditional]
    norm_num

/-- The genuine ordered-slice mechanism gives an explicit geometric lower
bound for balancedness on every native two-row rectangle. -/
theorem one_sub_eight_ninths_pow_le_rectBalancedProbability_twoRow (n : ℕ) :
    1 - (8 / 9 : ℝ) ^ (n + 1) ≤ rectBalancedProbability (n + 1) 2 := by
  have h := one_sub_pow_le_rectBalancedProbability (n + 1) 2 (orderedSlices n)
    (ε := 1 / 9) (by norm_num) (orderedSlices_subset_balanced n) (n + 1)
    (orderedSlices_conditional_floor n)
  have he : (1 : ℝ) - 1 / 9 = 8 / 9 := by norm_num
  rw [he] at h
  exact h

/-- The new nonempty ordered slices instantiate the existing high-probability
fixed-transverse transport with the uniform parameter `1/9`. -/
theorem tendsto_rectBalancedProbability_twoRow_of_orderedSlices :
    Tendsto (fun n => rectBalancedProbability (n + 1) 2) atTop (𝓝 1) := by
  exact tendsto_rectBalancedProbability_of_slice_floor (2 : ℕ)
    (fun m => orderedSlices m) (by norm_num) (by norm_num)
    (fun m => orderedSlices_conditional_floor m) orderedSlices_subset_balanced


/-- At the penultimate index the uniform lower bound is attained exactly. -/
theorem orderedSlices_penultimate_conditional (n : ℕ) :
    ((rectUniformMeasure (n + 2) 2)[|
      (sliceUnion (orderedSlices (n + 1)) n)ᶜ]).real
      (orderedSlices (n + 1) n) = 1 / 9 := by
  rw [orderedSlices_early_conditional (Nat.lt_succ_self n)]
  have he₁ : n + 1 - n = 1 := by omega
  have he₂ : n + 1 + 1 - n = 2 := by omega
  rw [he₁, he₂]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub,
    Nat.cast_one, Nat.cast_ofNat]
  rw [show n.succ + 2 = n + 3 by omega, pow_add]
  have hD : ((2 : ℝ) ^ n * 2 ^ 3 + 2 ^ n * 10) ≠ 0 := by positivity
  field_simp [hD]
  ring


/-- No active slice is empty: both the early and terminal cardinalities are
strictly positive on the actual carrier. -/
theorem stateCard_orderedSlices_pos {n j : ℕ} (hj : j < n + 1) :
    0 < stateCard n (orderedSlices n j) := by
  by_cases hjn : j < n
  · exact card_orderedSlices_pos_of_lt hjn
  · have hje : j = n := by omega
    subst j
    rw [card_orderedSlices_terminal]
    positivity

/-- **Fixed-transverse coherent conditional transport.** If the raw native
`N × 2` lifted laws converge on finite arrow cylinders to `π`, then their
balanced conditional laws converge to `π` on every such cylinder. The proof
uses the new uniform `1/9` ordered-slice floor; it is not inferred from a
standalone assertion that balanced mass tends to one. -/
theorem tendsto_rectBalancedFiniteVolumeMeasure_twoRow_of_raw
    (π : ProbabilityMeasure Environment)
    (hraw : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun n => (rectFiniteVolumeMeasure (n + 1) 2).real C) atTop
        (𝓝 ((π : Measure Environment).real C)))
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun n => (rectBalancedFiniteVolumeMeasure (n + 1) 2).real C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
  exact tendsto_rectBalancedFiniteVolumeMeasure_real_of_slice_floor (2 : ℕ) π hraw
    (fun n => orderedSlices n) (by norm_num) (by norm_num)
    (fun n => orderedSlices_conditional_floor n) orderedSlices_subset_balanced hC

end

end SquareIce.TorusLimit.NativeBalancedOrderedTwoRow