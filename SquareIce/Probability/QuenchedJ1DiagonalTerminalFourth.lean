import SquareIce.Probability.QuenchedJ1TerminalCovariance

/-!
# Diagonal trace control of terminal-product squared moments

The covariance reduction in `QuenchedJ1TerminalCovariance` asks for a uniform
squared-moment bound on every entry of the terminal product matrix.  This file
reduces that premise to one scalar trace bound at each acceleration parameter.
The estimate uses the actual terminal products and their existing
integrability; it does not use the divergent raw-count majorant.

The diagonal trace bound remains an unproved physical input.  No terminal
uniform integrability, path tightness, quenched convergence or QIP is asserted
without its explicit hypothesis.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

/-- Pointwise Young domination of an actual terminal cross product by the two
corresponding diagonal products.  On the diagonal the right side is the
literal fourth power of a terminal coordinate. -/
theorem annealedTerminalCross_norm_sq_le_diagonal_average
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    ‖annealedTerminalCross sbar U T i j z‖ ^ 2 ≤
      (‖annealedTerminalCross sbar U T i i z‖ ^ 2 +
        ‖annealedTerminalCross sbar U T j j z‖ ^ 2) / 2 := by
  let x := planarCoordinate i (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z) true)
  let y := planarCoordinate j (scaledSquareIceEvaluation U T (startEndTime U)
    (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z) true)
  change ‖x * y‖ ^ 2 ≤ (‖x * x‖ ^ 2 + ‖y * y‖ ^ 2) / 2
  simp only [Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- Integrated diagonal-average bound for every actual annealed terminal
matrix entry.  Integrability is inherited from the existing terminal-product
fourth-moment theorem, including the regular-clock fallback. -/
theorem integral_annealedTerminalCross_norm_sq_le_diagonal_average
    (D : StationaryModel) (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
      ∂independentAnnealedLaw D 0) ≤
      ((∫ z, ‖annealedTerminalCross sbar U T i i z‖ ^ 2
        ∂independentAnnealedLaw D 0) +
       (∫ z, ‖annealedTerminalCross sbar U T j j z‖ ^ 2
        ∂independentAnnealedLaw D 0)) / 2 := by
  have hij := integrable_annealedTerminalCross_norm_sq D sbar U T i j
  have hii := integrable_annealedTerminalCross_norm_sq D sbar U T i i
  have hjj := integrable_annealedTerminalCross_norm_sq D sbar U T j j
  calc
    (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤
        ∫ z, (‖annealedTerminalCross sbar U T i i z‖ ^ 2 +
          ‖annealedTerminalCross sbar U T j j z‖ ^ 2) / 2
          ∂independentAnnealedLaw D 0 := by
      apply integral_mono hij ((hii.add hjj).div_const 2)
      exact fun z => annealedTerminalCross_norm_sq_le_diagonal_average
        sbar U T i j z
    _ = _ := by rw [integral_div, integral_add hii hjj]

/-- A single uniform bound on the trace of the actual terminal-product
squared-moment matrix controls every matrix entry by the same constant.  The
two diagonal terms are nonnegative; the off-diagonal terms use the preceding
Young bound. -/
theorem terminal_product_sq_bounds_of_diagonal_trace
    (D : StationaryModel) (sbar : ℝ → ℝ) (U : ℝ≥0) {S : ℝ}
    (htrace : ∀ T : ℝ≥0,
      (∫ z, ‖annealedTerminalCross sbar U T 0 0 z‖ ^ 2
        ∂independentAnnealedLaw D 0) +
      (∫ z, ‖annealedTerminalCross sbar U T 1 1 z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S) :
    ∀ (i j : Axis) (T : ℝ≥0),
      (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S := by
  have hnonneg (i : Axis) (T : ℝ≥0) :
      0 ≤ ∫ z, ‖annealedTerminalCross sbar U T i i z‖ ^ 2
        ∂independentAnnealedLaw D 0 :=
    integral_nonneg (fun z => sq_nonneg _)
  intro i j T
  have hdiag (i : Axis) :
      (∫ z, ‖annealedTerminalCross sbar U T i i z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S := by
    fin_cases i
    · exact (le_add_of_nonneg_right (hnonneg 1 T)).trans (htrace T)
    · exact (le_add_of_nonneg_left (hnonneg 0 T)).trans (htrace T)
  by_cases hij : i = j
  · subst j
    exact hdiag i
  · calc
      (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
          ∂independentAnnealedLaw D 0) ≤
          ((∫ z, ‖annealedTerminalCross sbar U T i i z‖ ^ 2
            ∂independentAnnealedLaw D 0) +
           (∫ z, ‖annealedTerminalCross sbar U T j j z‖ ^ 2
            ∂independentAnnealedLaw D 0)) / 2 :=
        integral_annealedTerminalCross_norm_sq_le_diagonal_average
          D sbar U T i j
      _ ≤ (S + S) / 2 := by
        exact div_le_div_of_nonneg_right (add_le_add (hdiag i) (hdiag j))
          (by norm_num)
       _ = S := by ring

/-- Existence of a uniform squared-moment bound for all terminal matrix
entries is exactly equivalent to existence of a uniform bound for the diagonal
trace.  The forward implication changes only the scalar witness, from `S` to
`2*S`; the reverse implication is the entrywise trace theorem above. -/
theorem terminal_product_sq_uniform_iff_diagonal_trace
    (D : StationaryModel) (sbar : ℝ → ℝ) (U : ℝ≥0) :
    (∃ S : ℝ, ∀ (i j : Axis) (T : ℝ≥0),
      (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S) ↔
    (∃ S : ℝ, ∀ T : ℝ≥0,
      (∫ z, ‖annealedTerminalCross sbar U T 0 0 z‖ ^ 2
        ∂independentAnnealedLaw D 0) +
      (∫ z, ‖annealedTerminalCross sbar U T 1 1 z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S) := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨2 * S, fun T => ?_⟩
    have h00 := hS 0 0 T
    have h11 := hS 1 1 T
    linarith
  · rintro ⟨S, htrace⟩
    exact ⟨S, terminal_product_sq_bounds_of_diagonal_trace D sbar U htrace⟩

/-- Quenched local `J₁` convergence plus a uniform bound on the **trace** of
the actual terminal-product squared moments gives the literal normalized
identity covariance.  This is strictly the same downstream covariance theorem
as before, with its four entrywise bounds reduced to one trace bound. -/
theorem normalizedIdentityCovariance_of_diagonal_trace_terminal_product_sq_bound
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    {S : ℝ}
    (htrace : ∀ T : ℝ≥0,
      (∫ z, ‖annealedTerminalCross sbar 1 T 0 0 z‖ ^ 2
        ∂independentAnnealedLaw D 0) +
      (∫ z, ‖annealedTerminalCross sbar 1 T 1 1 z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S) :
    NormalizedIdentityCovariance D sbar 0 := by
  have hnonneg (i : Axis) (T : ℝ≥0) :
      0 ≤ ∫ z, ‖annealedTerminalCross sbar 1 T i i z‖ ^ 2
        ∂independentAnnealedLaw D 0 :=
    integral_nonneg (fun z => sq_nonneg _)
  have hS : 0 ≤ S :=
    (add_nonneg (hnonneg 0 0) (hnonneg 1 0)).trans (htrace 0)
  exact normalizedIdentityCovariance_of_terminal_product_sq_bounds
    D sbar M hquenched hS
    (terminal_product_sq_bounds_of_diagonal_trace D sbar 1 htrace)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
