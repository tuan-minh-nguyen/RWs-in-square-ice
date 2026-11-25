/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousCorrectedFiniteFamilyFourth
import SquareIce.Probability.NormalizedContinuousTimeMaximal
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option maxHeartbeats 1000000

/-!
# Countable refinement to a bounded-horizon corrected path maximum

The finite-family fourth-moment estimate is extended through nested dyadic
partitions of `[0,T]`. Right continuity of the actual càdlàg corrected path
identifies the resulting real-valued countable supremum with the supremum over
all times in the bounded horizon. The terminal time is inserted separately.

The estimate retains the literal unfinished-current correction and the exact
terminal realized-Poisson/corrector/occupied-drift budget. It is a fixed-
horizon fourth-moment estimate, not an all-time statement, a scale-uniform UI
result, or a tightness theorem.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.ContinuousTimeMaximal

/-- The level-`n` dyadic partition of `[0,T]`, including both endpoints. -/
noncomputable def continuousCorrectedDyadicTimes (T : ℝ≥0) (n : ℕ) : Finset ℝ≥0 := by
  classical
  exact (Finset.range (2 ^ n + 1)).image (dyadicGridTime 0 T n)

lemma continuousCorrectedDyadicTimes_nonempty (T : ℝ≥0) (n : ℕ) :
    (continuousCorrectedDyadicTimes T n).Nonempty := by
  classical
  refine ⟨dyadicGridTime 0 T n 0, ?_⟩
  simp only [continuousCorrectedDyadicTimes, Finset.mem_image, Finset.mem_range]
  exact ⟨0, by simp, rfl⟩

lemma le_of_mem_continuousCorrectedDyadicTimes {T : ℝ≥0} {n : ℕ} {t : ℝ≥0}
    (ht : t ∈ continuousCorrectedDyadicTimes T n) : t ≤ T := by
  classical
  simp only [continuousCorrectedDyadicTimes, Finset.mem_image, Finset.mem_range] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  have hkn : k ≤ 2 ^ n := Nat.lt_succ_iff.mp hk
  calc
    dyadicGridTime 0 T n k ≤ dyadicGridTime 0 T n (2 ^ n) :=
      monotone_dyadicGridTime 0 T n hkn
    _ = T := dyadicGridTime_terminal (by simp) n

private lemma continuousCorrectedDyadicTimes_subset_succ (T : ℝ≥0) (n : ℕ) :
    continuousCorrectedDyadicTimes T n ⊆ continuousCorrectedDyadicTimes T (n + 1) := by
  classical
  intro t ht
  simp only [continuousCorrectedDyadicTimes, Finset.mem_image, Finset.mem_range] at ht ⊢
  obtain ⟨k, hk, rfl⟩ := ht
  refine ⟨2 * k, ?_, dyadicGridTime_refine 0 T n k⟩
  rw [pow_succ]
  omega

private lemma continuousCorrectedFiniteFamilyMaxNorm_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (z : QuenchedSpace) :
    0 ≤ continuousCorrectedFiniteFamilyMaxNorm i F ω start s hs z := by
  obtain ⟨t, ht⟩ := hs
  exact (norm_nonneg _).trans (Finset.le_sup'
    (fun t : ℝ≥0 => ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖) ht)

private lemma monotone_continuousCorrectedDyadicMaxNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    Monotone (fun n => continuousCorrectedFiniteFamilyMaxNorm i F ω start
      (continuousCorrectedDyadicTimes T n)
      (continuousCorrectedDyadicTimes_nonempty T n) z) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup'
    (continuousCorrectedDyadicTimes_nonempty T n)
    (fun t : ℝ≥0 => ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖)
  unfold continuousCorrectedFiniteFamilyMaxNorm
  rw [hmax]
  exact Finset.le_sup' (fun t : ℝ≥0 => ‖continuousCorrectedProcess
    (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)‖)
    (continuousCorrectedDyadicTimes_subset_succ T n ht)

/-- Real-valued path maximum obtained by countable dyadic refinement. -/
noncomputable def continuousCorrectedBoundedPathMaxNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  ⨆ n : ℕ, continuousCorrectedFiniteFamilyMaxNorm i F ω start
    (continuousCorrectedDyadicTimes T n)
    (continuousCorrectedDyadicTimes_nonempty T n) z

private lemma le_two_add_of_pow_four_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ^ 4 ≤ y) :
    x ≤ 2 + y := by
  have hy : 0 ≤ y := (pow_nonneg hx 4).trans hxy
  have hsq : x ^ 2 ≤ 1 + x ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hxself : x ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  nlinarith

private lemma bddAbove_continuousCorrectedDyadicMaxNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    BddAbove (Set.range (fun n => continuousCorrectedFiniteFamilyMaxNorm i F ω start
      (continuousCorrectedDyadicTimes T n)
      (continuousCorrectedDyadicTimes_nonempty T n) z)) := by
  refine ⟨2 + continuousCorrectedTerminalFourthMajorant F T z, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_two_add_of_pow_four_le
    (continuousCorrectedFiniteFamilyMaxNorm_nonneg i F ω start
      (continuousCorrectedDyadicTimes_nonempty T n) z)
    (continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal i F ω start
      (continuousCorrectedDyadicTimes_nonempty T n)
      (fun _ ht => le_of_mem_continuousCorrectedDyadicTimes ht) z)

private lemma bddAbove_continuousCorrectedPathNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    BddAbove (Set.range (fun t : Set.Iic T =>
      ‖continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 ((t : ℝ≥0) : ℝ)‖)) := by
  refine ⟨2 + continuousCorrectedTerminalFourthMajorant F T z, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_two_add_of_pow_four_le (norm_nonneg _)
    (norm_realizedContinuousCorrectedProcess_pow_four_le_terminal_of_le
      i F ω start t.property z)

private lemma continuousWithinAt_realizedCorrectedProcess_norm_Ioi
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (u : ℝ≥0) :
    ContinuousWithinAt (fun v : ℝ≥0 => ‖continuousCorrectedProcess
      (realizedJumpClock z.1) i F ω start z.2 (v : ℝ)‖) (Set.Ioi u) u := by
  have hreal := (isCadlagPath_continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2).1 (u : ℝ)
  exact hreal.norm.comp NNReal.continuous_coe.continuousAt.continuousWithinAt
    (fun _ hv => hv)

/-- Right continuity identifies the countable dyadic maximum with the literal
supremum over every time in `[0,T]`; the terminal value is inserted separately. -/
theorem continuousCorrectedBoundedPathMaxNorm_eq_iSup
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    continuousCorrectedBoundedPathMaxNorm i F ω start T z =
      ⨆ t : Set.Iic T, ‖continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 ((t : ℝ≥0) : ℝ)‖ := by
  let _ : Nonempty (Set.Iic T) := ⟨⟨0, by simp⟩⟩
  apply le_antisymm
  · refine ciSup_le fun n => ?_
    obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup'
      (continuousCorrectedDyadicTimes_nonempty T n)
      (fun t : ℝ≥0 => ‖continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)‖)
    unfold continuousCorrectedFiniteFamilyMaxNorm
    rw [hmax]
    exact le_ciSup (bddAbove_continuousCorrectedPathNorm i F ω start T z)
      ⟨t, le_of_mem_continuousCorrectedDyadicTimes ht⟩
  · refine ciSup_le fun t => ?_
    refine le_of_forall_lt fun b hb => ?_
    have htT : (t : ℝ≥0) ≤ T := t.property
    rcases eq_or_lt_of_le htT with heq | ht
    · have hterminal : dyadicGridTime 0 T 0 1 = T := by
        simpa using dyadicGridTime_terminal (s := 0) (t := T) (by simp) 0
      have hmem : T ∈ continuousCorrectedDyadicTimes T 0 := by
        classical
        simp only [continuousCorrectedDyadicTimes, Finset.mem_image, Finset.mem_range]
        exact ⟨1, by simp, hterminal⟩
      have hle : ‖continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (T : ℝ)‖ ≤
          continuousCorrectedFiniteFamilyMaxNorm i F ω start
            (continuousCorrectedDyadicTimes T 0)
            (continuousCorrectedDyadicTimes_nonempty T 0) z := by
        unfold continuousCorrectedFiniteFamilyMaxNorm
        exact Finset.le_sup' (fun t : ℝ≥0 => ‖continuousCorrectedProcess
          (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)‖) hmem
      rw [heq] at hb
      exact hb.trans_le (hle.trans (le_ciSup_of_le
        (bddAbove_continuousCorrectedDyadicMaxNorm i F ω start T z) 0 le_rfl))
    · have hcont := continuousWithinAt_realizedCorrectedProcess_norm_Ioi
        i F ω start z t
      have hevent : {u : ℝ≥0 | b < ‖continuousCorrectedProcess
          (realizedJumpClock z.1) i F ω start z.2 (u : ℝ)‖} ∈ 𝓝[>] (t : ℝ≥0) :=
        hcont (Ioi_mem_nhds hb)
      obtain ⟨c, htc, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 hevent
      obtain ⟨n, k, hk, htk, _hkT, hkc⟩ := exists_dyadicGridTime_between
        (s := 0) (u := (t : ℝ≥0)) (t := T) (b := c) (by simp) ht htc
      have hmem : dyadicGridTime 0 T n k ∈ continuousCorrectedDyadicTimes T n := by
        classical
        simp only [continuousCorrectedDyadicTimes, Finset.mem_image, Finset.mem_range]
        exact ⟨k, Nat.lt_succ_of_le hk, rfl⟩
      have hbk : b < ‖continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (dyadicGridTime 0 T n k : ℝ)‖ := hc ⟨htk, hkc⟩
      exact hbk.trans_le ((Finset.le_sup' (fun t : ℝ≥0 => ‖continuousCorrectedProcess
        (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)‖) hmem).trans
          (le_ciSup_of_le (bddAbove_continuousCorrectedDyadicMaxNorm
            i F ω start T z) n le_rfl))

lemma continuousCorrectedBoundedPathMaxNorm_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    0 ≤ continuousCorrectedBoundedPathMaxNorm i F ω start T z := by
  exact (continuousCorrectedFiniteFamilyMaxNorm_nonneg i F ω start
    (continuousCorrectedDyadicTimes_nonempty T 0) z).trans
    (le_ciSup (bddAbove_continuousCorrectedDyadicMaxNorm i F ω start T z) 0)

/-- The real-valued countable path maximum is measurable. -/
theorem measurable_continuousCorrectedBoundedPathMaxNorm
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    Measurable (continuousCorrectedBoundedPathMaxNorm i F ω start T) := by
  unfold continuousCorrectedBoundedPathMaxNorm
  exact Measurable.iSup fun n =>
    measurable_continuousCorrectedFiniteFamilyMaxNorm i F ω start _ _

/-- The full bounded-horizon fourth power retains the common terminal majorant. -/
theorem continuousCorrectedBoundedPathMaxNorm_pow_four_le_terminal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    (continuousCorrectedBoundedPathMaxNorm i F ω start T z) ^ 4 ≤
      continuousCorrectedTerminalFourthMajorant F T z := by
  change (⨆ n : ℕ, continuousCorrectedFiniteFamilyMaxNorm i F ω start
    (continuousCorrectedDyadicTimes T n)
    (continuousCorrectedDyadicTimes_nonempty T n) z) ^ 4 ≤ _
  rw [Real.iSup_pow (fun n => continuousCorrectedFiniteFamilyMaxNorm_nonneg
    i F ω start (continuousCorrectedDyadicTimes_nonempty T n) z) 4]
  exact ciSup_le fun n =>
    continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal i F ω start
      (continuousCorrectedDyadicTimes_nonempty T n)
      (fun _ ht => le_of_mem_continuousCorrectedDyadicTimes ht) z

private lemma integrable_terminalFourthMajorant_for_countablePathMax
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    Integrable (continuousCorrectedTerminalFourthMajorant F T)
      (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  exact (((hN.const_mul 8).add (integrable_const _)).add (integrable_const _))

/-- Integrability of the full bounded-horizon fourth power. -/
theorem integrable_continuousCorrectedBoundedPathMaxNorm_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    Integrable (fun z => (continuousCorrectedBoundedPathMaxNorm
      i F ω start T z) ^ 4) (independentQuenchedLaw ω start) := by
  apply (integrable_terminalFourthMajorant_for_countablePathMax F ω start T).mono'
    ((measurable_continuousCorrectedBoundedPathMaxNorm i F ω start T).pow_const 4
      |>.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (pow_nonneg
    (continuousCorrectedBoundedPathMaxNorm_nonneg i F ω start T z) 4)]
  exact continuousCorrectedBoundedPathMaxNorm_pow_four_le_terminal i F ω start T z

private lemma integral_terminalFourthMajorant_eq_budget_for_countablePathMax
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    (∫ z, continuousCorrectedTerminalFourthMajorant F T z
      ∂independentQuenchedLaw ω start) = continuousCorrectedFourthMomentBudget F T := by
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

/-- Bounded-horizon full-path fourth-moment estimate, with the exact finite-
family terminal budget and no grid-cardinality factor. -/
theorem integral_continuousCorrectedBoundedPathMaxNorm_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    (∫ z, (continuousCorrectedBoundedPathMaxNorm i F ω start T z) ^ 4
      ∂independentQuenchedLaw ω start) ≤ continuousCorrectedFourthMomentBudget F T := by
  calc
    (∫ z, (continuousCorrectedBoundedPathMaxNorm i F ω start T z) ^ 4
      ∂independentQuenchedLaw ω start) ≤
        ∫ z, continuousCorrectedTerminalFourthMajorant F T z
          ∂independentQuenchedLaw ω start :=
      integral_mono (integrable_continuousCorrectedBoundedPathMaxNorm_fourth
        i F ω start T) (integrable_terminalFourthMajorant_for_countablePathMax F ω start T)
        (continuousCorrectedBoundedPathMaxNorm_pow_four_le_terminal i F ω start T)
    _ = continuousCorrectedFourthMomentBudget F T :=
      integral_terminalFourthMajorant_eq_budget_for_countablePathMax F ω start T

/-- Normalized full-path estimate, retaining ordinary inverse-zero division. -/
theorem integral_continuousCorrectedBoundedPathMaxNorm_fourth_div_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (a : ℝ) :
    (∫ z, (continuousCorrectedBoundedPathMaxNorm i F ω start T z) ^ 4 / a ^ 4
      ∂independentQuenchedLaw ω start) ≤ continuousCorrectedFourthMomentBudget F T / a ^ 4 := by
  rw [integral_div]
  exact div_le_div_of_nonneg_right
    (integral_continuousCorrectedBoundedPathMaxNorm_fourth_le i F ω start T) (by positivity)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
