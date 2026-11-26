import SquareIce.Probability.RaySpinkaEssentialLoops

/-!
# Uniform sign-walk inputs for Ray--Spinka Corollaries 4.2 and 4.3

This file contains only finite, general sign-walk mechanisms. It does not
assert any essential-loop count estimate or identify a geometric exploration
with a uniform sign walk.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

noncomputable section

/-- Position after the listed fair signs, starting at `a`. -/
def essentialWalkPosition (a : ℤ) (w : List Bool) : ℤ :=
  a + (w.map walkStep).sum

/-- Every noninitial position on the path avoids the three-times integers. -/
def AvoidsThreeZFrom (a : ℤ) : List Bool → Prop
  | [] => True
  | b :: w => (a + walkStep b) % 3 ≠ 0 ∧
      AvoidsThreeZFrom (a + walkStep b) w

/-- The finite sign paths which avoid `3 ℤ` after every positive time. -/
def AvoidThreeZEvent (a : ℤ) (n : ℕ) : Set (Fin n → Bool) :=
  {x | AvoidsThreeZFrom a (List.ofFn x)}

noncomputable instance avoidThreeZEventFintype (a : ℤ) (n : ℕ) :
    Fintype (AvoidThreeZEvent a n) := by
  classical
  exact Subtype.fintype _

/-- Once the current position is not in `3 ℤ`, there is only one safe sign. -/
private def forcedStepThreeZ (a : ℤ) : Bool :=
  if (a + 1) % 3 = 0 then false else true

private lemma eq_forcedStepThreeZ {a : ℤ} (ha : a % 3 ≠ 0) {b : Bool}
    (hb : (a + walkStep b) % 3 ≠ 0) : b = forcedStepThreeZ a := by
  by_cases hp : (a + 1) % 3 = 0
  · simp only [forcedStepThreeZ, if_pos hp]
    cases b
    · rfl
    · exact False.elim (hb (by simpa [walkStep] using hp))
  · simp only [forcedStepThreeZ, if_neg hp]
    cases b <;> simp [walkStep] at hb ⊢
    all_goals omega

private def forcedTailThreeZ (a : ℤ) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
      forcedStepThreeZ a ::
        forcedTailThreeZ (a + walkStep (forcedStepThreeZ a)) n

private lemma eq_forcedTailThreeZ {a : ℤ} (ha : a % 3 ≠ 0) {w : List Bool}
    (hw : AvoidsThreeZFrom a w) : w = forcedTailThreeZ a w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
      have hb := hw.1
      have hbs : b = forcedStepThreeZ a := eq_forcedStepThreeZ ha hb
      have htail := ih hb hw.2
      simp only [List.length_cons, forcedTailThreeZ]
      rw [← hbs, ← htail]

private lemma cons_eq_cons_forcedTailThreeZ {a : ℤ} {b : Bool} {w : List Bool}
    (hw : AvoidsThreeZFrom a (b :: w)) :
    b :: w = b :: forcedTailThreeZ (a + walkStep b) w.length := by
  congr 1
  exact eq_forcedTailThreeZ hw.1 hw.2

private lemma avoidsThreeZ_eq_of_head_eq {a : ℤ} {w₁ w₂ : List Bool}
    (h₁ : AvoidsThreeZFrom a w₁) (h₂ : AvoidsThreeZFrom a w₂)
    (hl : w₁.length = w₂.length) (hh : w₁.head? = w₂.head?) : w₁ = w₂ := by
  cases w₁ with
  | nil => cases w₂ <;> simp_all
  | cons b₁ t₁ =>
      cases w₂ with
      | nil => simp at hh
      | cons b₂ t₂ =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst b₂
          simp only [List.length_cons] at hl
          have hl : t₁.length = t₂.length := Nat.add_right_cancel hl
          calc
            b₁ :: t₁ = b₁ :: forcedTailThreeZ (a + walkStep b₁) t₁.length :=
              cons_eq_cons_forcedTailThreeZ h₁
            _ = b₁ :: forcedTailThreeZ (a + walkStep b₁) t₂.length := by rw [hl]
            _ = b₁ :: t₂ := (cons_eq_cons_forcedTailThreeZ h₂).symm

/-- At most two paths of a fixed positive length avoid `3 ℤ`, uniformly in
the starting position. -/
theorem card_avoidThreeZEvent_le_two (a : ℤ) (n : ℕ) :
    Fintype.card (AvoidThreeZEvent a n) ≤ 2 := by
  classical
  cases n with
  | zero =>
      have h := Fintype.card_le_of_injective
        (fun _ : AvoidThreeZEvent a 0 => (0 : Fin 1))
        (fun x y _ => Subsingleton.elim x y)
      have h' : Fintype.card (AvoidThreeZEvent a 0) ≤ 1 := by simpa using h
      omega
  | succ n =>
      let f : AvoidThreeZEvent a (n + 1) → Bool := fun x => x.1 0
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply List.ofFn_injective
        apply avoidsThreeZ_eq_of_head_eq x.2 y.2 (by simp)
        simp only [List.ofFn_succ, List.head?_cons, Option.some.injEq]
        exact hxy
      simpa [f] using Fintype.card_le_of_injective f hf

/-- Explicit uniform failure probability for an `n`-step fair sign walk to
avoid `3 ℤ`. -/
theorem uniformWalkLaw_avoidThreeZ_le (a : ℤ) (n : ℕ) :
    (uniformWalkLaw n).toOuterMeasure (AvoidThreeZEvent a n) ≤
      (2 : ℝ≥0∞) / (2 ^ n : ℕ) := by
  rw [uniformWalkLaw, PMF.toOuterMeasure_uniformOfFintype_apply]
  calc
    (Fintype.card (AvoidThreeZEvent a n) : ℝ≥0∞) /
        (Fintype.card (Fin n → Bool) : ℝ≥0∞) =
        (Fintype.card (AvoidThreeZEvent a n) : ℝ≥0∞) / (2 ^ n : ℕ) := by
      norm_num [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    _ ≤ (2 : ℝ≥0∞) / (2 ^ n : ℕ) := by
      gcongr
      exact_mod_cast card_avoidThreeZEvent_le_two a n

/-- The same bound as a real-valued probability. -/
noncomputable def avoidThreeZProbability (a : ℤ) (n : ℕ) : ℝ :=
  ((uniformWalkLaw n).toOuterMeasure (AvoidThreeZEvent a n)).toReal

theorem avoidThreeZProbability_le (a : ℤ) (n : ℕ) :
    avoidThreeZProbability a n ≤ 2 / (2 ^ n : ℝ) := by
  have h := ENNReal.toReal_mono (by finiteness)
    (uniformWalkLaw_avoidThreeZ_le a n)
  simpa [avoidThreeZProbability, ENNReal.toReal_div] using h

/-- Exponential form of the general estimate used in Corollary 4.2:
`2 / 2^n = 2 * exp (-n * log 2)`. -/
theorem avoidThreeZProbability_le_two_mul_exp (a : ℤ) (n : ℕ) :
    avoidThreeZProbability a n ≤
      2 * Real.exp (-(n : ℝ) * Real.log 2) := by
  apply le_trans (avoidThreeZProbability_le a n)
  have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log]
    positivity
  rw [hpow, neg_mul, Real.exp_neg]
  exact le_rfl

private lemma essentialWalkPosition_take_succ (a : ℤ) (w : List Bool)
    (i : ℕ) (hi : i < w.length) :
    essentialWalkPosition a (w.take (i + 1)) =
      essentialWalkPosition a (w.take i) + walkStep w[i] := by
  rw [← List.take_concat_get' w i hi]
  simp only [essentialWalkPosition, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil]
  ring

/-- The corrected return time is never more than two steps after `N'`. -/
lemma zeroHeightWalkLength_le_add_two (N' : ℕ) :
    zeroHeightWalkLength N' ≤ N' + 2 := by
  by_cases hN : Even N' <;> simp [zeroHeightWalkLength, hN]

/-- On `N ≥ 2`, the corrected return time fits among the `N` strict inside
transitions following the `N'` outside transitions. -/
theorem zeroHeightWalkLength_le_add_of_two_le {N' N : ℕ} (hN : 2 ≤ N) :
    zeroHeightWalkLength N' ≤ N' + N := by
  exact (zeroHeightWalkLength_le_add_two N').trans (Nat.add_le_add_left hN N')

/-- On an existing nested trace with `N ≥ 2`, the corrected return time is
bounded by the actual explored length. -/
theorem essentialReturnWalkLength_le_length {X : Type*} {B : Finset X}
    {L : List (Finset X)} {i : ℕ} (hn : NestedDomainChain L)
    (hi : firstInsideIndex? B L = some i) (hN : 2 ≤ insideCount B L) :
    essentialReturnWalkLength B L ≤ L.length := by
  have hcount := insideCount_add_firstInsideIndex hn hi
  have hout := outsideCount_eq_firstInsideIndex hn hi
  have hfit := zeroHeightWalkLength_le_add_of_two_le
    (N' := i) (N := insideCount B L) hN
  simp only [essentialReturnWalkLength, hout]
  omega

private lemma essentialWalkPosition_pred_of_return {w : List Bool} {i : ℕ}
    (hi : i < w.length)
    (hreturn : essentialWalkPosition 0 (w.take (i + 1)) = 0) :
    essentialWalkPosition 0 (w.take i) = -walkStep w[i] := by
  rw [essentialWalkPosition_take_succ 0 w i hi] at hreturn
  linarith

/-- The first strict inside multiple-of-six time is exactly at the current
return time and the height there is exactly zero. -/
def FirstInsideZeroHeightAt (N' : ℕ) (w : List Bool) : Prop :=
  essentialWalkPosition 0 (w.take (zeroHeightWalkLength N')) = 0 ∧
    ∀ j, N' < j → j < zeroHeightWalkLength N' →
      (2 * essentialWalkPosition 0 (w.take j)) % 6 ≠ 0

/-- Deterministic content of the `N''` correction in Corollary 4.3. A return
at `N'' = N' + 1 + 1_{N' even}` forces `FirstInsideZeroHeightAt`. -/
theorem zeroHeightWalkLength_return_firstInside {N' : ℕ} {w : List Bool}
    (hlen : zeroHeightWalkLength N' ≤ w.length)
    (hreturn : essentialWalkPosition 0 (w.take (zeroHeightWalkLength N')) = 0) :
    FirstInsideZeroHeightAt N' w := by
  constructor
  · exact hreturn
  · intro j hjN hjlen
    by_cases he : Even N'
    · have hj : j = N' + 1 := by
        simp only [zeroHeightWalkLength, if_pos he] at hjlen
        omega
      subst j
      have hi : N' + 1 < w.length := by
        simp only [zeroHeightWalkLength, if_pos he] at hlen
        omega
      have hr : essentialWalkPosition 0 (w.take (N' + 1 + 1)) = 0 := by
        simpa [zeroHeightWalkLength, he, Nat.add_assoc] using hreturn
      have hp := essentialWalkPosition_pred_of_return hi hr
      cases hb : w[N' + 1] <;>
        simp [walkStep, hb] at hp ⊢ <;> rw [hp] <;> norm_num
    · simp only [zeroHeightWalkLength, if_neg he] at hjlen
      omega

end
end SquareIce.RaySpinka
