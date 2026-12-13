import SquareIce.Components.Crossings.ExactCrossingSourceTransfer

set_option warningAsError true

/-!
# Whole-space DKKLM log-linear rectangle normalization

This module isolates the scalar and probability conversion from DKKLM
`lemma:loglin` to the two rectangle fields of `UnpinnedDKKLM.SourceInput`.
The formal crossing rectangles have short side `n` and long side `48*n`, so the
whole-space theorem is used at aspect ratio `ρ = 48`.  Conditioning is on the
literal whole-space event `Set.univ`, not on an arbitrary normalized exterior
event.  The source spin law and its estimates remain hypotheses.
-/

open scoped ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.UnpinnedDKKLM

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- The uniform base obtained from DKKLM's log-linear estimate at aspect ratio
48.  The exponent is real, as in the source statement; it is not a new radius
or a probabilistic hypothesis. -/
noncomputable def logLinearQ (c : ℝ) : ℝ := 1 - c ^ (48 : ℝ)

lemma logLinearQ_pos {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 < logLinearQ c := by
  unfold logLinearQ
  have h := Real.rpow_lt_one hc.le hc1 (by norm_num : (0 : ℝ) < 48)
  linarith

lemma logLinearQ_lt_one {c : ℝ} (hc : 0 < c) (_hc1 : c < 1) :
    logLinearQ c < 1 := by
  unfold logLinearQ
  have h := Real.rpow_pos_of_pos hc (48 : ℝ)
  linarith

lemma logLinearQ_nonneg {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 ≤ logLinearQ c :=
  (logLinearQ_pos hc hc1).le

/-- Monotonicity in the source aspect ratio is in the correct direction:
`ρ ≤ 48` gives `1-c^ρ ≤ 1-c^48` for `0 < c < 1`. -/
lemma one_sub_rpow_le_logLinearQ {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hρ : ρ ≤ 48) : 1 - c ^ ρ ≤ logLinearQ c := by
  unfold logLinearQ
  have h := Real.rpow_le_rpow_of_exponent_ge hc hc1.le hρ
  linarith

/-- The aspect-ratio comparison survives the natural crossing-pair exponent. -/
lemma one_sub_rpow_pow_le_logLinearQ_pow {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hρ1 : 1 ≤ ρ) (hρ48 : ρ ≤ 48) (m : ℕ) :
    (1 - c ^ ρ) ^ m ≤ (logLinearQ c) ^ m := by
  have hcρ : c ^ ρ < 1 := Real.rpow_lt_one hc.le hc1 (by linarith)
  have hnonneg : 0 ≤ 1 - c ^ ρ := by linarith
  exact pow_le_pow_left₀ hnonneg (one_sub_rpow_le_logLinearQ hc hc1 hρ48) m

/-- The short-side parameter is at least four on the entire `SourceInput`
scale range.  In particular DKKLM's `w ≥ 1` side-length hypothesis holds. -/
lemma four_le_crossingN {t : ℝ} (ht : 32 ≤ t) : 4 ≤ crossingN t := by
  unfold crossingN
  apply Nat.le_floor
  norm_num
  linarith

lemma one_le_crossingN_real {t : ℝ} (ht : 32 ≤ t) :
    (1 : ℝ) ≤ (crossingN t : ℝ) := by
  have h4 := four_le_crossingN ht
  have h : 1 ≤ crossingN t := by omega
  exact_mod_cast h

/-- Whole-space log-linear estimate at an explicitly supplied aspect ratio.
The scalar comparison is the only additional step; the source event and its
natural threshold `2*m` are unchanged. -/
theorem measure_hasOrderedCrossings_le_logLinearQ_of_aspectRatio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (height : Ω → Lattice → ℤ) {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hρ1 : 1 ≤ ρ) (hρ48 : ρ ≤ 48)
    (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ) (sign : ℤ)
    (hsource : (μ[|Set.univ])
        {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
        ENNReal.ofReal ((1 - c ^ ρ) ^ m)) :
    μ {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
      ENNReal.ofReal ((logLinearQ c) ^ m) := by
  rw [ProbabilityTheory.cond_univ] at hsource
  exact hsource.trans (ENNReal.ofReal_le_ofReal
    (one_sub_rpow_pow_le_logLinearQ_pow hc hc1 hρ1 hρ48 m))

/-- Whole-space specialization of DKKLM's conditional log-linear estimate for
one oriented crossing event.  No measurability of the source event is needed:
Mathlib's measure of an arbitrary set and the conditional measure are used
literally, and `cond_univ` supplies the probability-space normalization. -/
theorem measure_hasOrderedCrossings_le_logLinearQ_of_wholeSpace
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (height : Ω → Lattice → ℤ) {c : ℝ} (x : Lattice) (t : ℝ) (d : Fin 4)
    (m : ℕ) (sign : ℤ)
    (hsource : (μ[|Set.univ])
        {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
        ENNReal.ofReal ((1 - c ^ (48 : ℝ)) ^ m)) :
    μ {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
      ENNReal.ofReal ((logLinearQ c) ^ m) := by
  simpa only [ProbabilityTheory.cond_univ, logLinearQ] using hsource

/-- Both exact `SourceInput` rectangle fields follow from the whole-space
specialization of `lemma:loglin`.  The quantifier over signs is restricted to
the two source orientations.  This theorem neither constructs a source law nor
discharges its arrow/height fields or either quadratic-arm estimate. -/
theorem rectangle_plus_minus_of_wholeSpace_loglin
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (height : Ω → Lattice → ℤ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hsource : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ) (sign : ℤ),
      sign = 1 ∨ sign = -1 → 32 ≤ t →
        (μ[|Set.univ])
          {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
          ENNReal.ofReal ((1 - c ^ (48 : ℝ)) ^ m)) :
    0 < logLinearQ c ∧ logLinearQ c < 1 ∧
      (∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ), 32 ≤ t →
        μ {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)} ≤
          ENNReal.ofReal ((logLinearQ c) ^ m)) ∧
      (∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ), 32 ≤ t →
        μ {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)} ≤
          ENNReal.ofReal ((logLinearQ c) ^ m)) := by
  refine ⟨logLinearQ_pos hc hc1, logLinearQ_lt_one hc hc1, ?_, ?_⟩
  · intro x t d m ht
    exact measure_hasOrderedCrossings_le_logLinearQ_of_wholeSpace
      height x t d m 1 (hsource x t d m 1 (Or.inl rfl) ht)
  · intro x t d m ht
    exact measure_hasOrderedCrossings_le_logLinearQ_of_wholeSpace
      height x t d m (-1) (hsource x t d m (-1) (Or.inr rfl) ht)

/-- Whole-space specialization of DKKLM's quadratic arm estimate for either
literal source orientation.  It preserves the real centre, real radii,
`4 ≤ r`, `r ≤ R/2`, the clipped `r+1 ≤ R-1` annulus, the natural threshold and
the exponent.  The source probability itself remains an explicit premise. -/
theorem measure_continuousSignedK_le_quadratic_of_wholeSpace
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (height : Ω → Lattice → ℤ) (x : ℝ × ℝ) (R r : ℝ) (m : ℕ)
    (β : ℝ) (s t : ℤ)
    (hsource : 4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
      (μ[|Set.univ])
        {u | m ≤ continuousSignedK (height u) x r R hshift s t} ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2))) :
    4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
      μ {u | m ≤ continuousSignedK (height u) x r R hshift s t} ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2)) := by
  intro hr hrR hshift
  simpa only [ProbabilityTheory.cond_univ] using hsource hr hrR hshift

end

end SquareIce.UnpinnedDKKLM
