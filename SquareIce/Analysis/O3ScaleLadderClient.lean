/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ScaleLadder

/-! Consumer checks for the deterministic completed-cycle scale induction. -/

namespace SquareIce.Analysis.CutoffComparison

open scoped BigOperators
open Filter

noncomputable section

-- The new `celgrow` induction is consumed together with the pre-existing
-- qrate cycle-identification error estimate, not with a replacement for it.
example {s R V : ℕ → ℝ} {c C cstar Cstar : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hs : ∀ j, 0 < s j)
    (hcstar : 0 < cstar) (hCstar : 0 < Cstar) (hR : ∀ j, 0 < R j)
    (hstep : ∀ j, c * s j ^ (3 / 4 : ℝ) ≤ s (j + 1) - s j)
    (herr : ∀ j,
      |s (j + 1) ^ 2 - s j ^ 2 - V (j + 1) + V j| ≤ C * s j ^ (3 / 2 : ℝ))
    (hsq_lower : ∀ j, cstar * s j ^ (7 / 4 : ℝ) ≤ s (j + 1) ^ 2 - s j ^ 2)
    (hsq_upper : ∀ j, s (j + 1) ^ 2 - s j ^ 2 ≤ 4 * Cstar * s j ^ (7 / 4 : ℝ))
    (hlog_lower : ∀ j,
      (1 / 2 : ℝ) * s j ^ (7 / 4 : ℝ) ≤ Real.log (R (j + 1) / R j))
    (hlog_upper : ∀ j,
      Real.log (R (j + 1) / R j) ≤ 2 * s j ^ (7 / 4 : ℝ)) (n : ℕ) :
    |s n ^ 2 - V n| ≤ |s 0 ^ 2 - V 0| +
        (C / c) * (s n ^ (7 / 4 : ℝ) - s 0 ^ (7 / 4 : ℝ)) ∧
      (s n ^ 2 - s 0 ^ 2) / (8 * Cstar) ≤ Real.log (R n / R 0) ∧
        Real.log (R n / R 0) ≤ (2 / cstar) * (s n ^ 2 - s 0 ^ 2) := by
  refine ⟨cycle_identification_error_le hc hC hs hstep herr n, ?_⟩
  exact celgrow_of_cycle_bounds hcstar hCstar hR hsq_lower hsq_upper
    hlog_lower hlog_upper n

example {s : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hs : ∀ j, 0 < s j)
    (hstep : ∀ j, c * s j ^ (3 / 4 : ℝ) ≤ s (j + 1) - s j) :
    Tendsto s atTop atTop ∧
      ∀ n : ℕ, s 0 + (n : ℝ) * (c * s 0 ^ (3 / 4 : ℝ)) ≤ s n := by
  exact ⟨tendsto_coefficient_atTop_of_cycle_steps hc hs hstep,
    coefficient_linear_lower_bound_of_cycle_steps hc hs hstep⟩

example {r' scoef s' κ : ℝ}
    (hr' : 0 < r') (hs : 0 < scoef) (hs' : 0 < s')
    (htarget : 1 ≤ r' * scoef ^ κ) :
    ∃ n : ℕ,
      (scoef / s') ^ κ ≤ (2 : ℝ) ^ n / (r' * s' ^ κ) ∧
        (2 : ℝ) ^ n / (r' * s' ^ κ) < 2 * (scoef / s') ^ κ := by
  exact exists_dyadicCutoff_normalized_ratio hr' hs hs' htarget

example {d scoef C c r : ℝ}
    (hr : 1 < r) (hc : 0 < c) (hC : 0 ≤ C)
    (hscale : c * (Real.log r) ^ (1 / 2 : ℝ) ≤ scoef)
    (hd : d ≤ C * scoef ^ (-1 / 2 : ℝ)) :
    d ≤ (C * c ^ (-1 / 2 : ℝ)) * (Real.log r) ^ (-1 / 4 : ℝ) := by
  exact defect_qrate_logQuarter_of_scale_lower hr hc hC hscale hd

end
end SquareIce.Analysis.CutoffComparison
