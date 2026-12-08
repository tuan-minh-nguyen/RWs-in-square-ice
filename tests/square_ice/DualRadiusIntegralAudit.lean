import SquareIce.Components.DualFill

open SquareIce

/-- The actual component selected by the interval `(5/2, 7/2]` has radius
three. Both cutoffs are applied to the same finite component. -/
theorem dualRadius_eq_three_of_between_halves {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite)
    (hlo : (5 : ℝ) / 2 < dualRadius h seed hC)
    (hhi : dualRadius h seed hC ≤ (7 : ℝ) / 2) :
    dualRadius h seed hC = 3 := by
  have hu := (dualRadius_le_iff_le_natFloor hC (by norm_num : (0 : ℝ) ≤ 7 / 2)).mp hhi
  have hl : ¬ dualRadius h seed hC ≤ (⌊(5 : ℝ) / 2⌋₊ : ℝ) := by
    exact fun h => (not_le_of_gt hlo)
      ((dualRadius_le_iff_le_natFloor hC (by norm_num)).mpr h)
  have hfloor : ⌊(5 : ℝ) / 2⌋₊ = 2 := by norm_num
  have hs : ⌊(7 : ℝ) / 2⌋₊ = 3 := by norm_num
  rw [hfloor] at hl
  rw [hs] at hu
  have hr := dualRadius_eq_natFloor h seed hC
  rw [hr] at hl hu ⊢
  norm_cast at hl hu ⊢
  omega

#print axioms SquareIce.planeFill_diam_eq_natFloor
#print axioms SquareIce.dualRadius_eq_natFloor
#print axioms SquareIce.dualRadius_le_iff_le_natFloor
#print axioms dualRadius_eq_three_of_between_halves
