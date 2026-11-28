import SquareIce.Analysis.PhysicalSourceZeroMode

/-!
# The physical nonzero-mode gap is not uniform in the period

The zero-mode theorem for the reversible-minimizer source removes only the
zero frequency.  Here we evaluate the exact physical nearest-neighbour symbol
at the fundamental nonzero frequency `(1, 0)`.  At period `n` its eigenvalue is
`1 - cos (2 * pi / n)`, bounded above by `2 * pi^2 / n^2`.  These eigenvalues are
strictly positive but accumulate at zero as the period grows.

Consequently no positive cutoff separates every nonzero physical frequency
from zero uniformly over all periods.  Equivalently, a fixed-period extinction
cutoff cannot be promoted to a common cutoff for the concrete lifted
finite-volume family.  The low-window statement below geometrically exhibits a
nonzero mode, but does **not** assert that its `sourceSpectralWeight` is
nonzero.  No nonperiodic spectral measure, scale-uniform resolvent estimate,
three-halves source bound, small-mass response bound, or changing-cell result
is claimed.  The source dictionary `driftXi = -2 * Phi` and augmented mass
`2 * lambda` are not changed or used as assumptions here.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.PeriodicPhysicalSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryModel
open SquareIce.Analysis.DissipativeSkewPair
open TranslationPeriod

/-- The first coordinate's fundamental frequency in the period-`n` physical
Fourier grid.  At period one it is zero; the nondegeneracy theorem excludes
that degenerate period explicitly. -/
def fundamentalFrequency (n : ℕ) : Freq n := (1, 0)

/-- The fundamental frequency is a genuine nonzero mode at every period
strictly larger than one. -/
theorem fundamentalFrequency_ne_zero (n : ℕ) [NeZero n] (hn : 1 < n) :
    fundamentalFrequency n ≠ 0 := by
  intro h
  have hc := congrArg Prod.fst h
  change (1 : ZMod n) = 0 at hc
  exact (ne_of_gt hn) (ZMod.one_eq_zero_iff.mp hc)

/-- Exact evaluation of the physical nearest-neighbour Laplacian symbol on the
fundamental mode.  The second coordinate contributes zero because its
character is one. -/
theorem spectralLambda_fundamentalFrequency (n : ℕ) [NeZero n] :
    spectralLambda (fundamentalFrequency n) =
      1 - Real.cos (2 * Real.pi / (n : ℝ)) := by
  unfold spectralLambda
  have hx : frequencyCharacter (fundamentalFrequency n)
      (vertexMod n (InfiniteVolume.step 0)) = ZMod.stdAddChar (1 : ZMod n) := by
    simp [frequencyCharacter, fundamentalFrequency, vertexMod, InfiniteVolume.step]
  have hy : frequencyCharacter (fundamentalFrequency n)
      (vertexMod n (InfiniteVolume.step 1)) = 1 := by
    simp [frequencyCharacter, fundamentalFrequency, vertexMod, InfiniteVolume.step]
  rw [hx, hy]
  have hc : ZMod.stdAddChar (1 : ZMod n) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by
    simpa using ZMod.stdAddChar_coe (N := n) (1 : ℤ)
  rw [hc]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) =
      ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  rw [Complex.exp_mul_I]
  simp only [RCLike.re_eq_complex_re, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, add_zero, zero_mul, sub_zero,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  ring

/-- A sharp-order upper bound for the fundamental physical eigenvalue,
obtained from `1 - x²/2 ≤ cos x` without replacing the actual symbol by a
fixed spectral floor. -/
theorem spectralLambda_fundamentalFrequency_le (n : ℕ) [NeZero n] :
    spectralLambda (fundamentalFrequency n) ≤ 2 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  rw [spectralLambda_fundamentalFrequency]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / (n : ℝ))
  calc
    1 - Real.cos (2 * Real.pi / (n : ℝ)) ≤
        (2 * Real.pi / (n : ℝ)) ^ 2 / 2 := by linarith
    _ = 2 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by ring

namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

/-- The actual symmetric part of a fundamental Fourier mode on any supplied
periodic `StationaryModel`, with the large-period eigenvalue made explicit. -/
theorem symmetricPart_modeOperator_fundamentalFrequency
    (P : TranslationPeriod D n) (V : D.H) :
    D.symmetricPart (modeOperator D (fundamentalFrequency n) V) =
      (-((1 - Real.cos (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ)) •
        modeOperator D (fundamentalFrequency n) V := by
  rw [P.symmetricPart_modeOperator, spectralLambda_fundamentalFrequency]

end TranslationPeriod

/-- Nonzero physical frequencies accumulate at zero as the period grows.  The
existential index `n` corresponds to period `n + 2`, avoiding the degenerate
period-zero and period-one cases without any hidden instance declaration. -/
theorem exists_largePeriod_nonzero_spectralLambda_pos_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ q : Freq (n + 2), q ≠ 0 ∧
      0 < spectralLambda q ∧ spectralLambda q < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi ^ 2 / ε)
  have hq : fundamentalFrequency (N + 2) ≠ 0 :=
    fundamentalFrequency_ne_zero (N + 2) (by omega)
  have hzero : spectralLambda (fundamentalFrequency (N + 2)) ≠ 0 := by
    intro hzero
    exact hq (AugmentedCutoffSpectral.spectralLambda_eq_zero_iff _ |>.mp hzero)
  have hpos : 0 < spectralLambda (fundamentalFrequency (N + 2)) :=
    lt_of_le_of_ne (spectralLambda_nonneg _) (Ne.symm hzero)
  refine ⟨N, fundamentalFrequency (N + 2), hq, hpos, ?_⟩
  apply (spectralLambda_fundamentalFrequency_le (N + 2)).trans_lt
  have hperiodpos : (0 : ℝ) < (((N + 2 : ℕ) : ℝ)) := by positivity
  have hNle : (N : ℝ) ≤ (((N + 2 : ℕ) : ℝ)) ^ 2 := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  apply (div_lt_iff₀ (sq_pos_of_pos hperiodpos)).2
  calc
    2 * Real.pi ^ 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    _ = ε * (N : ℝ) := mul_comm _ _
    _ ≤ ε * (((N + 2 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hNle hε.le

/-- No positive cutoff is simultaneously below every nonzero physical
Laplacian eigenvalue at every period.  In particular, the separate positive
cutoffs supplied by finite-period extinction cannot be chosen uniformly. -/
theorem no_uniform_positive_nonzero_spectralLambda_gap :
    ¬ ∃ gap : ℝ, 0 < gap ∧ ∀ (n : ℕ) [NeZero n] (q : Freq n),
      q ≠ 0 → gap ≤ spectralLambda q := by
  rintro ⟨gap, hgap, huniform⟩
  obtain ⟨n, q, hq, _hpos, hlt⟩ :=
    exists_largePeriod_nonzero_spectralLambda_pos_lt hgap
  exact (not_lt_of_ge (huniform (n + 2) q hq)) hlt

/-- For every positive mass scale, some large period has a nonzero frequency
in the literal physical low window after deleting its zero atom.  This is a
geometric membership statement only: the source at that mode may still be
zero, so no source-resolvent lower bound follows. -/
theorem exists_largePeriod_lowWindow_erase_zero_nonempty {lambda : ℝ}
    (hlambda : 0 < lambda) :
    ∃ n : ℕ, ((lowFrequencyWindow (n := n + 2) lambda).erase 0).Nonempty := by
  obtain ⟨n, q, hq, _hpos, hlt⟩ :=
    exists_largePeriod_nonzero_spectralLambda_pos_lt hlambda
  refine ⟨n, q, Finset.mem_erase.mpr ⟨hq, ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt.le⟩

end SquareIce.Analysis.PeriodicPhysicalSpectral
