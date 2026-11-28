import SquareIce.TorusLimit.Entropy.BoxEntropy

/-!
# Positive entropy of proper three-colourings

The odd parity class has colour zero. On the even parity class we place
colours one and two, with independent choices at the even-even sites.
-/

open SquareIce Environment RaySpinkaGeneralHeight RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

private def halfBoxIndex (n : ℕ) (v : Rectangle (n : ℤ) (n : ℤ)) :
    Fin (n / 2 + 1) × Fin (n / 2 + 1) := by
  have hv := v.property
  simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hv
  exact (⟨v.1.1.toNat / 2, by omega⟩, ⟨v.1.2.toNat / 2, by omega⟩)

private def evenBoxSite (n : ℕ) (v : Fin (n / 2 + 1) × Fin (n / 2 + 1)) :
    Rectangle (n : ℤ) (n : ℤ) := by
  have hfst := v.1.isLt
  have hsnd := v.2.isLt
  refine ⟨(2 * (v.1.val : ℤ), 2 * (v.2.val : ℤ)), ?_⟩
  simp only [Rectangle, Set.mem_Icc, Prod.le_def]
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

private lemma halfBoxIndex_evenBoxSite (n : ℕ)
    (v : Fin (n / 2 + 1) × Fin (n / 2 + 1)) :
    halfBoxIndex n (evenBoxSite n v) = v := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [halfBoxIndex, evenBoxSite] <;> omega

private def coloringOfEvenBoxChoices (n : ℕ)
    (a : Fin (n / 2 + 1) × Fin (n / 2 + 1) → Bool) : BoxColoring n := by
  let color (v : Rectangle (n : ℤ) (n : ℤ)) : ZMod 3 :=
    if (v.1.1 + v.1.2) % 2 = 0 then
      if a (halfBoxIndex n v) then 1 else 2
    else 0
  have hzero (v : Rectangle (n : ℤ) (n : ℤ)) :
      color v = 0 ↔ (v.1.1 + v.1.2) % 2 ≠ 0 := by
    have htwo : (2 : ZMod 3) ≠ 0 := by decide
    dsimp [color]
    split_ifs <;> simp_all
  refine ⟨color, ?_⟩
  intro v w hvw heq
  have hp : (v.1.1 + v.1.2) % 2 = 0 ↔ (w.1.1 + w.1.2) % 2 ≠ 0 := by
    rcases hvw with h | h | h | h <;>
      have hfst := congrArg Prod.fst h <;>
      have hsnd := congrArg Prod.snd h <;>
      simp only [east, north] at hfst hsnd <;> omega
  rw [← hzero w, ← heq, hzero v] at hp
  tauto

private lemma coloringOfEvenBoxChoices_injective (n : ℕ) :
    Function.Injective (coloringOfEvenBoxChoices n) := by
  intro a b hab
  funext v
  have heq := congrArg (fun c : BoxColoring n => c.1 (evenBoxSite n v)) hab
  have hp : ((evenBoxSite n v).1.1 + (evenBoxSite n v).1.2) % 2 = 0 := by
    dsimp [evenBoxSite]
    omega
  simp only [coloringOfEvenBoxChoices, hp, if_true, halfBoxIndex_evenBoxSite] at heq
  cases ha : a v <;> cases hb : b v
  · rfl
  · exfalso
    exact (by decide : (2 : ZMod 3) ≠ 1) (by simpa [ha, hb] using heq)
  · exfalso
    exact (by decide : (1 : ZMod 3) ≠ 2) (by simpa [ha, hb] using heq)
  · rfl

/-- The even-even sites provide independent binary choices in each box. -/
theorem pow_le_card_boxColoring (n : ℕ) :
    2 ^ (n / 2 + 1) ^ 2 ≤ Fintype.card (BoxColoring n) := by
  simpa [Fintype.card_fun, pow_two] using
    Fintype.card_le_of_injective _ (coloringOfEvenBoxChoices_injective n)

/-- There is a positive lower bound on the entropy per site of every box. -/
theorem log_two_div_four_le_boxEntropyRatio (n : ℕ) :
    Real.log 2 / 4 ≤ boxEntropyRatio n := by
  have hcard := pow_le_card_boxColoring n
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (n / 2 + 1) ^ 2)
    (show (2 : ℝ) ^ (n / 2 + 1) ^ 2 ≤ Fintype.card (BoxColoring n) by
      exact_mod_cast hcard)
  rw [Real.log_pow, Nat.cast_pow] at hlog
  have hside : (n : ℝ) + 1 ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ 2 * (n / 2 + 1) by omega)
  have hsquare : ((n : ℝ) + 1) ^ 2 ≤ 4 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 1) hside 2
    nlinarith
  unfold boxEntropyRatio boxLogCount
  apply (le_div_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ Real.log 2 / 4 by positivity)
  linarith

theorem boxTopologicalEntropy_pos : 0 < boxTopologicalEntropy := by
  apply lt_of_lt_of_le (show 0 < Real.log 2 / 4 by positivity)
  exact ge_of_tendsto' tendsto_boxEntropyRatio log_two_div_four_le_boxEntropyRatio

end SquareIce.TorusLimit.Entropy
