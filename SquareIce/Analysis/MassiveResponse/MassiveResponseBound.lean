import SquareIce.Analysis.MassiveResponse.MassiveScales

/-! # Passage from the massive discrepancy to the energy estimate -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Real

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem rescaled_discrepancy {C s d E D V A B : ℝ}
    (hC : 0 < C) (hs : 1 ≤ s)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (he : Real.sqrt E ≤ 2 * Real.sqrt s)
    (hv : |V - E| ≤ D + 2 * Real.sqrt E * Real.sqrt D)
    (h : D ≤ A * Real.sqrt D + B * Real.sqrt V)
    (hB : 0 ≤ B) (hb : B * s ^ 2 ≤ C)
    (ha : (A + B) * Real.sqrt s ≤ 2 + s * Real.sqrt d + 2 * C) :
    Real.sqrt D * Real.sqrt s ≤ (3 + 4 * C) * (s * Real.sqrt d + 1) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hs' : Real.sqrt s ≤ s := (Real.sqrt_le_iff.mpr ⟨hs₀.le, by nlinarith only [hs]⟩)
  have hv' : Real.sqrt V ≤ Real.sqrt D + Real.sqrt E :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by
      linarith only [(abs_le.mp hv).2, Real.sq_sqrt hE, Real.sq_sqrt hD]⟩)
  have hbe : B * Real.sqrt E * s ≤ 2 * C := by
    have h' := he.trans (mul_le_mul_of_nonneg_left hs' (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' hB) hs₀.le, hb]
  have hh : D ≤ (A + B) * Real.sqrt D + B * Real.sqrt E := by
    linarith only [h, mul_le_mul_of_nonneg_left hv' hB]
  let Y := Real.sqrt D * Real.sqrt s
  let X := s * Real.sqrt d
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hi : Y ^ 2 ≤ (2 + X + 2 * C) * Y + 2 * C := by
    calc
      _ = D * s := by rw [show Y = _ from rfl, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hs₀.le]
      _ ≤ ((A + B) * Real.sqrt D + B * Real.sqrt E) * s :=
        mul_le_mul_of_nonneg_right hh hs₀.le
      _ = (A + B) * Real.sqrt s * Y + B * Real.sqrt E * s := by
        dsimp only [Y]
        rw [show (A + B) * Real.sqrt s * (Real.sqrt D * Real.sqrt s) =
            (A + B) * Real.sqrt D * (Real.sqrt s) ^ 2 by ring, Real.sq_sqrt hs₀.le]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha hY) hbe
  change Y ≤ (3 + 4 * C) * (X + 1)
  by_cases hsmall : Y ≤ 1
  · nlinarith only [hsmall, hX, hC, mul_nonneg hC.le hX]
  have hlarge : 1 ≤ Y := le_of_not_ge hsmall
  have h₁ := le_mul_of_one_le_right (show 0 ≤ 2 * C by positivity) hlarge
  have h₂ : Y ≤ 2 + X + 4 * C := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hlarge)
    linarith only [hi, h₁]
  linarith only [h₂, hX, mul_nonneg hC.le hX]

/-- For a massive energy V, the trial energy E and the squared discrepancy D,
we estimate the deviation from the finite-cell prediction. -/
theorem exists_planar_massive_response_bound {C : ℝ} (hC : 0 < C) :
    ∃ K > (0 : ℝ), ∀ {ν s d V E D : ℝ},
      1 ≤ ν → 1 ≤ s → 0 ≤ d → d ≤ 1 → 0 ≤ V → 0 ≤ E → 0 ≤ D →
      |E - (s - ν)| ≤ 2 * ν⁻¹ * s⁻¹ + s * Real.sqrt d →
      |V - E| ≤ D + 2 * Real.sqrt E * Real.sqrt D →
      D ≤ (Real.sqrt (2 * ν⁻¹ * s⁻¹) +
        (Real.sqrt (ν * (s * d / 2)) + C * s⁻¹ ^ 99) / Real.sqrt ν) * Real.sqrt D +
          C * s⁻¹ ^ 99 * Real.sqrt V →
      |V - (s - ν)| ≤ K * (s * Real.sqrt d + 1) := by
  let H := 3 + 4 * C
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨2 * H ^ 2 + 4 * H + 2, by positivity, ?_⟩
  intro ν s d V E D hν hs hd hd₁ _hV hE hD he hv h
  have hν₀ := zero_lt_one.trans_le hν
  have hs₀ := zero_lt_one.trans_le hs
  have hs' : Real.sqrt s ≤ s := (Real.sqrt_le_iff.mpr ⟨hs₀.le, by nlinarith only [hs]⟩)
  have hν' : 1 ≤ Real.sqrt ν := Real.one_le_sqrt.mpr hν
  have hds : Real.sqrt d ≤ 1 := by simpa using Real.sqrt_le_sqrt hd₁
  have hx := mul_le_mul_of_nonneg_left hds hs₀.le
  have he₀ : 2 * ν⁻¹ * s⁻¹ ≤ 2 :=
    (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hs)).trans
      (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hν))
  have he' : Real.sqrt E ≤ 2 * Real.sqrt s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hs₀.le]
    linarith only [(abs_le.mp he).2, he₀, hx, hν, hs]
  let B := C * s⁻¹ ^ 99
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hb : B * s ^ 2 ≤ C := by
    dsimp only [B]
    rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) hC.le
  have hb' : B * Real.sqrt s ≤ C := (mul_le_mul_of_nonneg_left
    (hs'.trans (by nlinarith only [hs] : s ≤ s ^ 2)) hB).trans hb
  have hfirst : Real.sqrt (2 * ν⁻¹ * s⁻¹) * Real.sqrt s ≤ 2 := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc, inv_mul_cancel₀ hs₀.ne', mul_one]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [inv_le_one_of_one_le₀ hν]⟩
  have hsec : Real.sqrt (ν * (s * d / 2)) * Real.sqrt s ≤
      s * Real.sqrt d * Real.sqrt ν := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hν₀.le]
    linarith only [show 0 ≤ s ^ 2 * d * ν by positivity]
  have hsum : (Real.sqrt (ν * (s * d / 2)) + B) / Real.sqrt ν * Real.sqrt s ≤
      s * Real.sqrt d + C := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hsec, hb', le_mul_of_one_le_right hC.le hν']
  have hbound : Real.sqrt D * Real.sqrt s ≤ H * (s * Real.sqrt d + 1) := by
    apply rescaled_discrepancy hC hs hE hD he' hv h hB hb
    dsimp only [B] at hsum hb'
    linarith only [hfirst, hsum, hb']
  let X := s * Real.sqrt d + 1
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hX₂ : X ≤ 2 * s := by dsimp only [X]; linarith only [hx, hs]
  have hD' : D ≤ 2 * H ^ 2 * X := by
    have hsq := pow_le_pow_left₀ (by positivity) hbound 2
    rw [mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hs₀.le, mul_pow] at hsq
    change D * s ≤ H ^ 2 * X ^ 2 at hsq
    apply le_of_mul_le_mul_right _ hs₀
    linarith only [hsq, mul_le_mul_of_nonneg_left hX₂ (mul_nonneg (sq_nonneg H) hX)]
  have hcross : 2 * Real.sqrt E * Real.sqrt D ≤ 4 * H * X := by
    change _ ≤ H * X at hbound
    linarith only [mul_le_mul_of_nonneg_right he' (Real.sqrt_nonneg D), hbound]
  have he₁ : |E - (s - ν)| ≤ 2 * X := by
    dsimp only [X]
    linarith only [he, he₀, show 0 ≤ s * Real.sqrt d by positivity]
  change _ ≤ _ * X
  linarith only [abs_sub_le V E (s - ν), he₁, hv, hcross, hD']

end
end SquareIce.FiniteCell.ShortInterval
