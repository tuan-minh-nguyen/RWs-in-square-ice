import SquareIce.TorusLimit.BalancedCommonCluster

/-!
# Maximal-winding sectors in the balanced complement

Balancedness imposes only one of the two zero-winding conditions.  On every
positive even torus we construct two explicit balanced sectors whose vertical
arrows are all forward or all backward.  Half the rows have forward horizontal
arrows and half have backward horizontal arrows.  These configurations are
balanced, but their other winding is maximal rather than zero.

Both sectors inject into the complement of the both-zero-winding subtype.  The
resulting cardinality inequality gives an explicit positive lower bound for
the complementary-winding probability and proves that the second conditioning
probability is strictly less than one at every positive even size.  The lower
bound depends on the torus size; no uniform lower bound, density limit, weak
cluster identification, or DKKLM/Gibbs statement is inferred.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- A choice of exactly half the rows on a positive even torus. -/
private def StripeRows (m : ℕ) [NeZero (2 * m)] :=
  {S : Finset (ZMod (2 * m)) // S ∈ Finset.powersetCard m Finset.univ}

private noncomputable instance stripeRowsFintype (m : ℕ) [NeZero (2 * m)] :
    Fintype (StripeRows m) := by
  classical
  exact Finset.Subtype.fintype _

/-- Striped arrows: rows selected by `S` point forward horizontally, all other
rows point backward horizontally, and every vertical arrow has orientation
`v`.  Horizontal arrows are constant along each horizontal cycle. -/
private noncomputable def stripeConfiguration (m : ℕ) (v : Bool)
    (S : Finset (ZMod (2 * m))) : Configuration (2 * m) where
  arrow x i :=
    if i = 0 then
      (if x.2 ∈ S then .forward else .backward)
    else
      (if v then .forward else .backward)

private lemma ice_stripeConfiguration (m : ℕ) (v : Bool)
    (S : Finset (ZMod (2 * m))) : IceConfiguration (stripeConfiguration m v S) := by
  classical
  intro x
  simp [IceAt, Fin.sum_univ_two, step, stripeConfiguration, Arrow.value]

private noncomputable def stripeEnvironment (m : ℕ) (v : Bool)
    (S : Finset (ZMod (2 * m))) : IceEnvironment (2 * m) :=
  ⟨stripeConfiguration m v S, ice_stripeConfiguration m v S⟩

/-- The signed sum of the striped horizontal arrows is twice the excess of
selected rows over unselected rows. -/
private lemma stripeConfiguration_horizontalSum (m : ℕ) [NeZero (2 * m)]
    (v : Bool) (S : Finset (ZMod (2 * m))) :
    (∑ b : ZMod (2 * m), arrowIntValue
      ((stripeEnvironment m v S).1.arrow (0, b) 0)) =
        2 * (S.card : ℤ) - (2 * m : ℕ) := by
  classical
  have h (b : ZMod (2 * m)) :
      arrowIntValue ((stripeEnvironment m v S).1.arrow (0, b) 0) =
        2 * (if b ∈ S then (1 : ℤ) else 0) - 1 := by
    by_cases hb : b ∈ S <;> simp [stripeEnvironment, stripeConfiguration,
      arrowIntValue, hb]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

private lemma StripeRows.card (m : ℕ) [NeZero (2 * m)] (S : StripeRows m) :
    S.1.card = m :=
  (Finset.mem_powersetCard.mp S.2).2

private noncomputable def stripeBalanced (m : ℕ) [NeZero (2 * m)]
    (v : Bool) (S : StripeRows m) : BalancedEnvironment (2 * m) :=
  ⟨stripeEnvironment m v S.1, by
    apply (balanced_iff_base _).2
    rw [stripeConfiguration_horizontalSum, StripeRows.card]
    norm_num⟩

private lemma stripeEnvironment_verticalSum (m : ℕ) [NeZero (2 * m)]
    (v : Bool) (S : Finset (ZMod (2 * m))) :
    (∑ a : ZMod (2 * m), arrowIntValue
      ((stripeEnvironment m v S).1.arrow (a, 0) 1)) =
        if v then (2 * m : ℤ) else -(2 * m : ℤ) := by
  cases v <;> simp [stripeEnvironment, stripeConfiguration, arrowIntValue]

private lemma stripeEnvironment_verticalSum_ne_zero (m : ℕ) [NeZero (2 * m)]
    (v : Bool) (S : Finset (ZMod (2 * m))) :
    (∑ a : ZMod (2 * m), arrowIntValue
      ((stripeEnvironment m v S).1.arrow (a, 0) 1)) ≠ 0 := by
  rw [stripeEnvironment_verticalSum]
  have hm : (2 * m : ℤ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (2 * m))
  cases v <;> simp [hm]

private lemma stripeEnvironment_not_zeroHorizontalWinding
    (m : ℕ) [NeZero (2 * m)] (v : Bool) (S : Finset (ZMod (2 * m))) :
    ¬ ZeroHorizontalWinding (stripeEnvironment m v S) := by
  intro h
  exact stripeEnvironment_verticalSum_ne_zero m v S
    ((zeroHorizontalWinding_iff_base _).1 h)

private noncomputable def zeroWindingToBalanced (m : ℕ) [NeZero (2 * m)]
    (ω : ZeroWindingEnvironment (2 * m)) : BalancedEnvironment (2 * m) :=
  ⟨ω.1, ω.2.1⟩

private lemma zeroWindingToBalanced_injective (m : ℕ) [NeZero (2 * m)] :
    Function.Injective (zeroWindingToBalanced m) := by
  intro ω η h
  apply Subtype.ext
  exact congrArg (fun z : BalancedEnvironment (2 * m) => z.1) h

private lemma stripeBalanced_injective (m : ℕ) [NeZero (2 * m)] :
    Function.Injective (fun p : Bool × StripeRows m => stripeBalanced m p.1 p.2) := by
  rintro ⟨v, S⟩ ⟨w, T⟩ h
  have henv : stripeEnvironment m v S.1 = stripeEnvironment m w T.1 :=
    congrArg (fun z : BalancedEnvironment (2 * m) => z.1) h
  have hvw : v = w := by
    have ha := congrArg
      (fun z : IceEnvironment (2 * m) => z.1.arrow (0, 0) 1) henv
    cases v <;> cases w <;> simp [stripeEnvironment, stripeConfiguration] at ha ⊢
  subst w
  have hrows : S.1 = T.1 := by
    ext b
    have ha := congrArg
      (fun z : IceEnvironment (2 * m) => z.1.arrow (0, b) 0) henv
    by_cases hbS : b ∈ S.1 <;> by_cases hbT : b ∈ T.1 <;>
      simp [stripeEnvironment, stripeConfiguration, hbS, hbT] at ha ⊢
  have hST : S = T := Subtype.ext hrows
  cases hST
  rfl

private lemma zeroWindingToBalanced_ne_stripeBalanced
    (m : ℕ) [NeZero (2 * m)] (ω : ZeroWindingEnvironment (2 * m))
    (p : Bool × StripeRows m) :
    zeroWindingToBalanced m ω ≠ stripeBalanced m p.1 p.2 := by
  intro h
  have henv : ω.1 = stripeEnvironment m p.1 p.2.1 :=
    congrArg (fun z : BalancedEnvironment (2 * m) => z.1) h
  have hz := ω.2.2
  rw [henv] at hz
  exact stripeEnvironment_not_zeroHorizontalWinding m p.1 p.2.1 hz

/-- The union map from both zero winding and the two maximal-winding striped
sectors to the balanced state space. -/
private noncomputable def balancedWindingSumMap (m : ℕ) [NeZero (2 * m)] :
    ZeroWindingEnvironment (2 * m) ⊕ (Bool × StripeRows m) →
      BalancedEnvironment (2 * m)
  | .inl ω => zeroWindingToBalanced m ω
  | .inr p => stripeBalanced m p.1 p.2

private lemma balancedWindingSumMap_injective (m : ℕ) [NeZero (2 * m)] :
    Function.Injective (balancedWindingSumMap m) := by
  rintro (ω | p) (η | q) h
  · have heq := zeroWindingToBalanced_injective m h
    cases heq
    rfl
  · exact (zeroWindingToBalanced_ne_stripeBalanced m ω q h).elim
  · exact (zeroWindingToBalanced_ne_stripeBalanced m η p h.symm).elim
  · have heq := stripeBalanced_injective m h
    cases heq
    rfl

private lemma card_stripeRows (m : ℕ) [NeZero (2 * m)] :
    Fintype.card (StripeRows m) = Nat.choose (2 * m) m := by
  classical
  change Fintype.card ↥(Finset.powersetCard m
    (Finset.univ : Finset (ZMod (2 * m)))) = Nat.choose (2 * m) m
  rw [Fintype.card_coe, Finset.card_powersetCard]
  simp

/-- Both maximal-winding striped sectors fit disjointly beside the actual
both-zero-winding subtype inside the balanced state space. -/
theorem card_zeroWinding_add_two_mul_choose_le_card_balanced
    (m : ℕ) [NeZero (2 * m)] :
    Fintype.card (ZeroWindingEnvironment (2 * m)) +
      2 * Nat.choose (2 * m) m ≤ Fintype.card (BalancedEnvironment (2 * m)) := by
  classical
  have h := Fintype.card_le_of_injective (balancedWindingSumMap m)
    (balancedWindingSumMap_injective m)
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    card_stripeRows] using h

/-- A balanced torus with every vertical arrow backward and maximal nonzero
transverse winding exists at every positive even size. -/
theorem exists_balanced_maximal_nonzero_winding
    (m : ℕ) [NeZero (2 * m)] :
    ∃ ω : BalancedEnvironment (2 * m),
      (∑ a : ZMod (2 * m), arrowIntValue (ω.1.1.arrow (a, 0) 1)) =
        -(2 * m : ℤ) := by
  classical
  have hcard : 0 < Fintype.card (StripeRows m) := by
    rw [card_stripeRows]
    exact Nat.choose_pos (by omega)
  let S : StripeRows m := Classical.choice (Fintype.card_pos_iff.mp hcard)
  refine ⟨stripeBalanced m false S, ?_⟩
  exact stripeEnvironment_verticalSum m false S.1

/-- The second conditioning probability plus the explicit proportion of the
two maximal-winding sectors is at most one.  All normalizers are the actual
finite balanced-state-space cardinalities. -/
theorem balancedHorizontalPeriodProbability_add_maximalWindingRatio_le_one
    (k : ℕ) :
    balancedHorizontalPeriodProbability k +
        (2 * Nat.choose (2 * (k + 1)) (k + 1) : ℝ) /
          Fintype.card (BalancedEnvironment (2 * (k + 1))) ≤ 1 := by
  let Z := Fintype.card (ZeroWindingEnvironment (2 * (k + 1)))
  let B := Fintype.card (BalancedEnvironment (2 * (k + 1)))
  let C := Nat.choose (2 * (k + 1)) (k + 1)
  have hcard : Z + 2 * C ≤ B :=
    card_zeroWinding_add_two_mul_choose_le_card_balanced (k + 1)
  have hreal : (Z : ℝ) + (2 * C : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hcard
  have hB : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < B)
  rw [balancedHorizontalPeriodProbability_eq_card]
  change (Z : ℝ) / (B : ℝ) + (2 * C : ℝ) / (B : ℝ) ≤ 1
  calc
    (Z : ℝ) / (B : ℝ) + (2 * C : ℝ) / (B : ℝ) =
        ((Z : ℝ) + (2 * C : ℝ)) / (B : ℝ) := by ring
    _ ≤ (B : ℝ) / (B : ℝ) := div_le_div_of_nonneg_right hreal hB.le
    _ = 1 := div_self hB.ne'

/-- The two maximal-winding sectors have strictly positive cardinality
proportion in every positive even balanced torus. -/
theorem maximalWindingRatio_pos (k : ℕ) :
    0 < (2 * Nat.choose (2 * (k + 1)) (k + 1) : ℝ) /
      Fintype.card (BalancedEnvironment (2 * (k + 1))) := by
  apply div_pos
  · exact_mod_cast (show 0 < 2 * Nat.choose (2 * (k + 1)) (k + 1) by
      exact Nat.mul_pos (by decide) (Nat.choose_pos (by omega)))
  · positivity

/-- The balanced probability of the additional zero-horizontal-winding event
is always strictly below one: its complement contains both maximal-winding
sectors. -/
theorem balancedHorizontalPeriodProbability_lt_one (k : ℕ) :
    balancedHorizontalPeriodProbability k < 1 := by
  have h := balancedHorizontalPeriodProbability_add_maximalWindingRatio_le_one k
  have hp := maximalWindingRatio_pos k
  linarith

/-- The complementary-winding probability is the exact residual `1-p`. -/
theorem balancedHorizontalPeriodComplementProbability_eq_one_sub (k : ℕ) :
    (balancedProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1)))ᶜ =
      1 - balancedHorizontalPeriodProbability k := by
  rw [measureReal_compl (measurableSet_horizontalPeriodZero (2 * (k + 1))),
    probReal_univ]
  rfl

/-- The full complementary-winding event has at least the explicit mass of
the two injected maximal-winding sectors. -/
theorem maximalWindingRatio_le_balancedHorizontalPeriodComplementProbability
    (k : ℕ) :
    (2 * Nat.choose (2 * (k + 1)) (k + 1) : ℝ) /
        Fintype.card (BalancedEnvironment (2 * (k + 1))) ≤
      (balancedProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1)))ᶜ := by
  rw [balancedHorizontalPeriodComplementProbability_eq_one_sub]
  have h := balancedHorizontalPeriodProbability_add_maximalWindingRatio_le_one k
  linarith

/-- In particular, the entire complementary-winding event is nonzero on every
positive even torus, not merely at the two-torus client. -/
theorem balancedHorizontalPeriodComplementProbability_pos (k : ℕ) :
    0 < (balancedProbability k : Measure Environment).real
      (horizontalPeriodZero (2 * (k + 1)))ᶜ :=
  lt_of_lt_of_le (maximalWindingRatio_pos k)
    (maximalWindingRatio_le_balancedHorizontalPeriodComplementProbability k)

end

end SquareIce.TorusLimit
