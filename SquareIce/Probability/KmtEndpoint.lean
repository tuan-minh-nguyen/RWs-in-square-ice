import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A terminal-marginal adapter for the Elboim--Sly Poisson KMT interface

This is an independent, project-owned proof about the exact finite-dimensional
carrier used by `ElboimSly.poisson_kmt_coupling` at commit
`3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46`. The upstream theorem is a
hypothesis here: this file neither imports nor reproduces it. The result only
passes from the uniform finite-prefix deviation event to the terminal sum. It
says nothing about exponential-gap trajectories, continuous time, Skorokhod
convergence, or square-ice martingale increments.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.SourceAssessment.KMT

/-- The product carrier of real-valued Poisson and Gaussian increment vectors. -/
abbrev Sample (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ)

/-- Centered Poisson-minus-Gaussian increment at one coordinate. -/
def centeredIncrement {N : ℕ} (p : Sample N) (i : Fin N) : ℝ :=
  p.1 i - 1 - p.2 i

/-- Centered partial sum through `j`, with the source's `i ≤ j` convention. -/
def prefixError {N : ℕ} (p : Sample N) (j : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ j), centeredIncrement p i

/-- The centered sum of the entire finite increment vector. -/
def terminalError {N : ℕ} (p : Sample N) : ℝ :=
  ∑ i, centeredIncrement p i

/-- A uniform-prefix KMT bad event, varying only the displacement `x`. -/
def prefixExceeds (N : ℕ) (C x : ℝ) : Set (Sample N) :=
  {p | ∃ j : Fin N, C * Real.log N + x ≤ |prefixError p j|}

/-- The corresponding terminal-marginal bad event. -/
def terminalExceeds (N : ℕ) (C x : ℝ) : Set (Sample N) :=
  {p | C * Real.log N + x ≤ |terminalError p|}

/-- The last prefix is the full sum (finite sums over `Finset.univ.filter`). -/
@[simp] theorem prefixError_last {n : ℕ} (p : Sample (n + 1)) :
    prefixError p (Fin.last n) = terminalError p := by
  unfold prefixError terminalError
  congr 1
  ext i
  simp [Fin.le_last]

/-- The terminal bad event is contained in the uniform-prefix bad event. -/
theorem terminalExceeds_subset_prefixExceeds {n : ℕ} (C x : ℝ) :
    terminalExceeds (n + 1) C x ⊆ prefixExceeds (n + 1) C x := by
  intro p hp
  exact ⟨Fin.last n, by simpa [terminalExceeds, prefixExceeds] using hp⟩

/-- Pass a source-shaped uniform-prefix KMT tail bound to the terminal law.
Only probability finiteness is needed; no marginal-law hypothesis is used. -/
theorem measureReal_terminalExceeds_le {n : ℕ}
    (Q : Measure (Sample (n + 1))) [IsProbabilityMeasure Q]
    (C K lam x : ℝ) (hx : 0 ≤ x)
    (hKMT : ∀ y : ℝ, 0 ≤ y →
      Q.real (prefixExceeds (n + 1) C y) ≤ K * Real.exp (-lam * y)) :
    Q.real (terminalExceeds (n + 1) C x) ≤ K * Real.exp (-lam * x) := by
  exact (measureReal_mono (terminalExceeds_subset_prefixExceeds C x)).trans (hKMT x hx)

end SquareIce.SourceAssessment.KMT
