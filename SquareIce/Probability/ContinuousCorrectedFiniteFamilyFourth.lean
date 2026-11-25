/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousCorrectedStoppedFourth

/-!
# Finite-family fourth moments of the continuous corrected path

For a nonempty finite set of deterministic times bounded by a common horizon,
the running maximum of the norm of the actual continuous corrected coordinate
has an integrable fourth power.  Its fourth moment is bounded by the *same*
terminal realized-Poisson/corrector/occupied-drift budget as one stopped value;
there is no finite-set-cardinality factor.  The proof selects an attaining time
in the finite set and uses the terminal clock majorant.

The time set is finite and deterministic.  Nothing here asserts a supremum over
uncountably many times, a maximal inequality over stopping times, scale-uniform
uniform integrability, class DL, or tightness.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

/-- The exact deterministic right-hand side in the fixed-horizon fourth-moment
estimate.  The first term is the rate-two Poisson fourth moment at `T`; the
other two terms are the bounded-corrector and occupied-drift budgets. -/
def continuousCorrectedFourthMomentBudget
    (F : BoundedObservable) (T : ℝ≥0) : ℝ :=
  8 * ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
    7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) +
  64 * (2 * F.bound) ^ 4 +
  64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4

/-- The literal pathwise maximum norm over a nonempty finite family of
nonnegative deterministic times.  The unfinished-current correction remains
part of `continuousCorrectedProcess`. -/
noncomputable def continuousCorrectedFiniteFamilyMaxNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : Finset ℝ≥0) (hs : s.Nonempty) (z : QuenchedSpace) : ℝ :=
  s.sup' hs fun t => ‖continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (t : ℝ)‖

/-- Every deterministic-time value up to `T` is dominated by the common
terminal fourth majorant.  This is the deterministic-time special case of the
pathwise stopped estimate; no stopping property is needed. -/
theorem norm_realizedContinuousCorrectedProcess_pow_four_le_terminal_of_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {t T : ℝ≥0} (htT : t ≤ T) (z : QuenchedSpace) :
    ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖ ^ 4 ≤
      continuousCorrectedTerminalFourthMajorant F T z := by
  have h := norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
    (τ := fun _ : QuenchedSpace => (t : WithTop ℝ≥0)) (T := T)
    i F ω start (fun _ => by exact_mod_cast htT) z
  simpa only [stoppedValue_const] using h

/-- Finite maxima of the measurable deterministic-time corrected norms are
measurable. -/
theorem measurable_continuousCorrectedFiniteFamilyMaxNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : Finset ℝ≥0) (hs : s.Nonempty) :
    Measurable (continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs) := by
  have h : Measurable (s.sup' hs (fun t => fun z : QuenchedSpace =>
      ‖continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)‖)) := by
    apply Finset.measurable_sup'
    intro t _ht
    exact (measurable_realized_continuousCorrectedProcess i F ω start t).norm
  unfold continuousCorrectedFiniteFamilyMaxNorm
  convert h using 1
  ext z
  simp only [Finset.sup'_apply]

/-- The fourth power of the finite-family maximum norm is dominated by one
terminal majorant.  In particular the bound has no `s.card` factor. -/
theorem continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (z : QuenchedSpace) :
    (continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs z) ^ 4 ≤
      continuousCorrectedTerminalFourthMajorant F T z := by
  obtain ⟨t, hts, hmax⟩ := Finset.exists_mem_eq_sup' hs
    (fun t : ℝ≥0 => ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖)
  change (s.sup' hs fun t => ‖continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (t : ℝ)‖) ^ 4 ≤ _
  rw [hmax]
  exact norm_realizedContinuousCorrectedProcess_pow_four_le_terminal_of_le
    i F ω start (hsT t hts) z

private lemma integrable_continuousCorrectedTerminalFourthMajorant_for_finiteFamily
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    Integrable (continuousCorrectedTerminalFourthMajorant F T)
      (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  exact (((hN.const_mul 8).add (integrable_const _)).add (integrable_const _))

/-- The finite-family running maximum has an integrable fourth power. -/
theorem integrable_continuousCorrectedFiniteFamilyMaxNorm_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    Integrable (fun z =>
      (continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs z) ^ 4)
      (independentQuenchedLaw ω start) := by
  apply (integrable_continuousCorrectedTerminalFourthMajorant_for_finiteFamily
    F ω start T).mono'
    ((measurable_continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs).pow_const 4
      |>.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal
    i F ω start hs hsT z

private lemma integral_continuousCorrectedTerminalFourthMajorant_eq_budget
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    (∫ z, continuousCorrectedTerminalFourthMajorant F T z
      ∂independentQuenchedLaw ω start) =
      continuousCorrectedFourthMomentBudget F T := by
  let P := independentQuenchedLaw ω start
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) P :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  have hNint : (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) =
      (2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ) := by
    change (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) = _
    rw [independentQuenchedLaw, integral_prod _ hN]
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
      (integral_realizedCount_fourth T)
  unfold continuousCorrectedTerminalFourthMajorant continuousCorrectedFourthMomentBudget
  calc
    (∫ z, (8 * (realizedCount z.1 T : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4) ∂P) =
        (∫ z : QuenchedSpace, (8 * (realizedCount z.1 T : ℝ) ^ 4 +
          64 * (2 * F.bound) ^ 4) ∂P) +
        ∫ _z : QuenchedSpace, 64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 ∂P :=
      integral_add ((hN.const_mul 8).add (integrable_const _)) (integrable_const _)
    _ = 8 * (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) +
        (64 * (2 * F.bound) ^ 4 +
          64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4) := by
      rw [integral_add (hN.const_mul 8) (integrable_const _), integral_const_mul,
        integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul]
      ring
    _ = _ := by rw [hNint]; ring

/-- Exact finite-horizon maximal fourth-moment bound for the actual continuous
corrected coordinate.  The finite set is arbitrary apart from nonemptiness and
the displayed common horizon bound. -/
theorem integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    (∫ z, (continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs z) ^ 4
      ∂independentQuenchedLaw ω start) ≤
      continuousCorrectedFourthMomentBudget F T := by
  calc
    (∫ z, (continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs z) ^ 4
      ∂independentQuenchedLaw ω start) ≤
        ∫ z, continuousCorrectedTerminalFourthMajorant F T z
          ∂independentQuenchedLaw ω start :=
      integral_mono
        (integrable_continuousCorrectedFiniteFamilyMaxNorm_fourth
          i F ω start hs hsT)
        (integrable_continuousCorrectedTerminalFourthMajorant_for_finiteFamily
          F ω start T)
        (continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal
          i F ω start hs hsT)
    _ = continuousCorrectedFourthMomentBudget F T :=
      integral_continuousCorrectedTerminalFourthMajorant_eq_budget F ω start T

/-- The same finite-family maximum bound after deterministic normalization by
`a`.  As in the existing endpoint theorem, ordinary zero division is retained
on both sides, so no nonzero-denominator premise is hidden. -/
theorem integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_div_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (a : ℝ) :
    (∫ z, (continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs z) ^ 4 / a ^ 4
      ∂independentQuenchedLaw ω start) ≤
      continuousCorrectedFourthMomentBudget F T / a ^ 4 := by
  rw [integral_div]
  exact div_le_div_of_nonneg_right
    (integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_le
      i F ω start hs hsT) (by positivity)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
