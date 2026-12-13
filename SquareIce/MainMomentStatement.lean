import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open Set MeasureTheory
open scoped BigOperators

namespace SquareIce

/-- Nguyen's `D(λ)` for a real-valued annealed second-moment function `N`.
Mathlib's integral is used here only as notation: the model layer must prove
integrability from the rate-two clock before using analytic identities. -/
noncomputable def secondMomentLaplace (N : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * N t

/-- The Laplace half of `thm:main`, including both inequalities. -/
def LaplaceLogBounds (N : ℝ → ℝ) (C lam0 : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
    C⁻¹ * Real.sqrt (Real.log lam⁻¹) ≤
        lam ^ 2 * secondMomentLaplace N lam ∧
      lam ^ 2 * secondMomentLaplace N lam ≤
        C * Real.sqrt (Real.log lam⁻¹)

/-- Time bounds from an explicit threshold `T`. -/
def TimeLogBoundsFrom (N : ℝ → ℝ) (C T : ℝ) : Prop :=
  ∀ t : ℝ, T ≤ t →
    C⁻¹ * (t * Real.sqrt (Real.log t)) ≤ N t ∧
      N t ≤ C * (t * Real.sqrt (Real.log t))

/-- Two-sided logarithmic moment and Laplace control. Instantiating `N` with
`fun t ↦ E |X_t|²` gives the moment order; the normalized covariance corollary
and the full `qip`/`thm:main` remain separate obligations. -/
def MainMomentStatement (N : ℝ → ℝ) : Prop :=
  ∃ C lam0 : ℝ, 1 < C ∧ 0 < lam0 ∧ lam0 ≤ (1 / 2 : ℝ) ∧
    LaplaceLogBounds N C lam0 ∧
    ∃ T : ℝ, TimeLogBoundsFrom N C T

/-- Constants proved separately for the Laplace and time conclusions can be
combined into the single constant required by the paper. -/
theorem mainMomentStatement_of_separate_constants
    (N : ℝ → ℝ) {C_L C_T lam0 T : ℝ}
    (hC_L : 1 < C_L) (hC_T : 1 < C_T)
    (hlam0 : 0 < lam0) (hlam0_half : lam0 ≤ (1 / 2 : ℝ))
    (hLaplace : LaplaceLogBounds N C_L lam0)
    (hTime : TimeLogBoundsFrom N C_T T) :
    MainMomentStatement N := by
  let C := max C_L C_T
  have hC_Lpos : 0 < C_L := by linarith
  have hC_Tpos : 0 < C_T := by linarith
  have hC_L_le : C_L ≤ C := le_max_left _ _
  have hC_T_le : C_T ≤ C := le_max_right _ _
  have hC : 1 < C := lt_of_lt_of_le hC_L hC_L_le
  have hCpos : 0 < C := by linarith
  have hinvL : C⁻¹ ≤ C_L⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hC_Lpos hC_L_le
  have hinvT : C⁻¹ ≤ C_T⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hC_Tpos hC_T_le
  refine ⟨C, lam0, hC, hlam0, hlam0_half, ?_, max T 1, ?_⟩
  · intro lam hlam hlam_small
    obtain ⟨hlower, hupper⟩ := hLaplace lam hlam hlam_small
    have hsqrt : 0 ≤ Real.sqrt (Real.log lam⁻¹) := Real.sqrt_nonneg _
    constructor
    · exact (mul_le_mul_of_nonneg_right hinvL hsqrt).trans hlower
    · exact hupper.trans (mul_le_mul_of_nonneg_right hC_L_le hsqrt)
  · intro t ht
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht1 : (1 : ℝ) ≤ t := (le_max_right _ _).trans ht
    obtain ⟨hlower, hupper⟩ := hTime t htT
    have hweight : 0 ≤ t * Real.sqrt (Real.log t) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    constructor
    · exact (mul_le_mul_of_nonneg_right hinvT hweight).trans hlower
    · exact hupper.trans (mul_le_mul_of_nonneg_right hC_T_le hweight)

end SquareIce
