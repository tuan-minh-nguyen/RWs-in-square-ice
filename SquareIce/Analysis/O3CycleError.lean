import SquareIce.Analysis.AlternatingComparison

/-!
# Accumulation of the changing-cutoff comparison errors

The error in one complete comparison cycle is of order s^(3/2),
whereas the coefficient increases by at least c*s^(3/4).
A direct power-difference inequality bounds the sum by s_N^(7/4).
No asymptotic integration or differentiability is needed.
-/

namespace SquareIce.Analysis.CutoffComparison
open scoped BigOperators
noncomputable section

/-- The increasing power controls the left-endpoint weighted increment. -/
theorem power_seven_fourths_increment {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    x^(3/4:ℝ)*(y-x)≤y^(7/4:ℝ)-x^(7/4:ℝ) := by
  have hy : 0<y := hx.trans_le hxy
  have hpow : x^(3/4:ℝ)≤y^(3/4:ℝ) :=
    Real.rpow_le_rpow hx.le hxy (by norm_num)
  have hx' : x^(7/4:ℝ)=x*x^(3/4:ℝ) := by
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add hx,Real.rpow_one]
  have hy' : y^(7/4:ℝ)=y*y^(3/4:ℝ) := by
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add hy,Real.rpow_one]
  rw [hx',hy']
  have h := mul_le_mul_of_nonneg_left hpow hy.le
  linarith only [h]

/-- The exact error budget in the completed iterations in qrate. -/
theorem sum_cycle_errors_le {s : ℕ→ℝ} {c : ℝ}
    (hc : 0<c) (hs : ∀ j,0<s j)
    (hstep : ∀ j,c*s j^(3/4:ℝ)≤ s (j+1)-s j) (n : ℕ) :
    c*(∑ j ∈ Finset.range n,s j^(3/2:ℝ))≤
      s n^(7/4:ℝ)-s 0^(7/4:ℝ) := by
  have hpoint (j : ℕ) :
      c*s j^(3/2:ℝ)≤ s (j+1)^(7/4:ℝ)-s j^(7/4:ℝ) := by
    have hp : 0≤ s j^(3/4:ℝ) := Real.rpow_nonneg (hs j).le _
    have hmono : s j≤ s (j+1) := by
      have hnon := (mul_nonneg hc.le hp).trans (hstep j)
      linarith only [hnon]
    calc
      c*s j^(3/2:ℝ) = s j^(3/4:ℝ)*(c*s j^(3/4:ℝ)) := by
        rw [show (3/2:ℝ)=3/4+3/4 by norm_num,Real.rpow_add (hs j)]
        ring
      _ ≤ s j^(3/4:ℝ)*(s (j+1)-s j) :=
        mul_le_mul_of_nonneg_left (hstep j) hp
      _ ≤ _ := power_seven_fourths_increment (hs j) hmono
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range n,(s (j+1)^(7/4:ℝ)-s j^(7/4:ℝ)) :=
      Finset.sum_le_sum fun j _ => hpoint j
    _ = _ := Finset.sum_range_sub (fun j => s j^(7/4:ℝ)) n

/-- Transfer of the actual per-cycle transverse-energy error to the
qident estimate at every completed iteration. The sequence V records
the transverse energy at the actual selected cutoff in each cycle. -/
theorem cycle_identification_error_le {s V : ℕ→ℝ} {c C : ℝ}
    (hc : 0<c) (hC : 0≤C) (hs : ∀ j,0<s j)
    (hstep : ∀ j,c*s j^(3/4:ℝ)≤ s (j+1)-s j)
    (herr : ∀ j, |s (j+1)^2-s j^2-V (j+1)+V j|≤C*s j^(3/2:ℝ))
    (n : ℕ) :
    |s n^2-V n|≤|s 0^2-V 0|+(C/c)*(s n^(7/4:ℝ)-s 0^(7/4:ℝ)) := by
  let d : ℕ→ℝ := fun j => s j^2-V j
  have he (j : ℕ) : |d (j+1)-d j|≤C*s j^(3/2:ℝ) := by
    have h : d (j+1)-d j=s (j+1)^2-s j^2-V (j+1)+V j := by
      dsimp [d]
      ring
    rw [h]
    exact herr j
  have hsum := sum_cycle_errors_le hc hs hstep n
  have hbud : C*(∑ j ∈ Finset.range n,s j^(3/2:ℝ))≤
      (C/c)*(s n^(7/4:ℝ)-s 0^(7/4:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hsum (div_nonneg hC hc.le)
    have heq : (C/c)*(c*(∑ j ∈ Finset.range n,s j^(3/2:ℝ)))=
        C*(∑ j ∈ Finset.range n,s j^(3/2:ℝ)) := by
      field_simp [hc.ne']
    rwa [heq] at h
  change |d n|≤|d 0|+_
  have htel : d n=d 0+∑ j ∈ Finset.range n,(d (j+1)-d j) := by
    rw [Finset.sum_range_sub]
    ring
  calc
    |d n|≤|d 0|+|∑ j ∈ Finset.range n,(d (j+1)-d j)| := by
      rw [htel]
      exact abs_add_le _ _
    _ ≤ |d 0|+∑ j ∈ Finset.range n,|d (j+1)-d j| :=
      add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ |d 0|+∑ j ∈ Finset.range n,C*s j^(3/2:ℝ) :=
      add_le_add_right (Finset.sum_le_sum fun j _ => he j) _
    _ ≤ _ := by rw [← Finset.mul_sum]; exact add_le_add_right hbud _

end
end SquareIce.Analysis.CutoffComparison
