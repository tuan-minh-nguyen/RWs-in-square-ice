import SquareIce.Analysis.HeightSpectrum.CumulativePhysicalCovarianceRange

/-!
# Large compatible periods and the cumulative zero atom

For a fixed finite cumulative cutoff, the covariance range and an exact
translation period cooperate: when the period is at least twice the cutoff,
every nonzero residue has either its canonical representative or its negative
outside the covariance range.  Real symmetry of the stationary pairing then
makes every nonzero term in the zero-mode average vanish.

The resulting formula is exact, `period^2 * Z = ‖V‖^2`, and is stated only for
a supplied compatible `TranslationPeriod`.  It is neither a nonperiodic
spectral construction nor a claim that a fixed-period atom is zero.  Physical
E3 and almost-everywhere component finiteness remain explicit hypotheses.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativeLargePeriodZeroAtom

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalCovarianceRange

noncomputable section

/-- Real symmetry of a stationary translated pairing.  Only the unitary
translation action is used; reality of the observable is not needed. -/
private lemma re_inner_translateLp_neg (D : StationaryModel) (V : H D)
    (z : Lattice) :
    re ⟪V, PhaseAugmented.translateLp D 2 (-z) V⟫_ℂ =
      re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ := by
  have hcomp : PhaseAugmented.translateLp D 2 z
      (PhaseAugmented.translateLp D 2 (-z) V) = V := by
    rw [← PhaseAugmented.translateLp_add]
    simp
  have his := (PhaseAugmented.translateLp D 2 z).inner_map_map V
    (PhaseAugmented.translateLp D 2 (-z) V)
  rw [hcomp] at his
  rw [inner_re_symm V (PhaseAugmented.translateLp D 2 z V), his]

private lemma translateLp_eq_of_vertexMod_eq_aux
    {D : StationaryModel} {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {x y : Lattice} (hxy : vertexMod period x = vertexMod period y) (V : H D) :
    PhaseAugmented.translateLp D 2 x V = PhaseAugmented.translateLp D 2 y V := by
  have happly (z w : Lattice) (W : H D) :
      PhaseAugmented.translateLp D 2 z (PhaseAugmented.translateLp D 2 w W) =
        PhaseAugmented.translateLp D 2 (z + w) W := by
    rw [add_comm, PhaseAugmented.translateLp_add]
  have hp := P.apply (x - y) (by rw [vertexMod_sub, hxy, sub_self])
    (PhaseAugmented.translateLp D 2 y V)
  rw [happly, sub_add_cancel] at hp
  exact hp

/-- A nonzero modular coordinate and its negative cannot both have canonical
absolute value smaller than `r` when `2*r ≤ period`. -/
private lemma cutoff_le_abs_neg_val {period r : ℕ} [NeZero period]
    (hperiod : 2 * r ≤ period) (a : ZMod period) (ha : a ≠ 0)
    (haR : (a.val : ℝ) < (r : ℝ)) :
    (r : ℝ) <= (((-a).val : ℕ) : ℝ) := by
  have har : a.val < r := by exact_mod_cast haR
  have hle : r ≤ period - a.val := by omega
  rw [ZMod.neg_val, if_neg ha]
  exact_mod_cast hle

private lemma dist_zero_point {period : ℕ} [NeZero period] (a : Freq period) :
    lInfinityDist 0 (point a) = max (a.1.val : ℝ) (a.2.val : ℝ) := by
  simp [lInfinityDist, point]
  simp only [← ZMod.natCast_val]
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]

/-- For a nonzero residue outside the canonical cutoff ball, its negative is
already far.  Inside that ball, the same assertion follows from `2*r ≤ period`. -/
private lemma cutoff_le_dist_neg_point {period r : ℕ} [NeZero period]
    (hperiod : 2 * r ≤ period) (a : Freq period) (ha : a ≠ 0)
    (hnear : lInfinityDist 0 (point a) < (r : ℝ)) :
    (r : ℝ) ≤ lInfinityDist 0 (point (-a)) := by
  have hne : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Prod.ext h.1 h.2)
  rw [dist_zero_point] at hnear
  have h1 : (a.1.val : ℝ) < (r : ℝ) := (le_max_left _ _).trans_lt hnear
  have h2 : (a.2.val : ℝ) < (r : ℝ) := (le_max_right _ _).trans_lt hnear
  rw [dist_zero_point]
  rcases hne with ha1 | ha2
  · exact (cutoff_le_abs_neg_val hperiod a.1 ha1 h1).trans (le_max_left _ _)
  · exact (cutoff_le_abs_neg_val hperiod a.2 ha2 h2).trans (le_max_right _ _)

/-- Every nonzero residue covariance vanishes once the exact period is at least
`2 * 2^N`.  The proof uses either the residue representative or its negative;
no torus-distance strengthening of the full-plane covariance-range theorem is
introduced. -/
theorem re_inner_translate_cumulative_eq_zero_of_ne_of_largePeriod
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (N : ℕ) (hperiod : 2 * 2 ^ N ≤ period) (a : Freq period) (ha : a ≠ 0) :
    re ⟪cumulativeObservable D hfinite N,
      PhaseAugmented.translateLp D 2 (point a)
        (cumulativeObservable D hfinite N)⟫_ℂ = 0 := by
  let V := cumulativeObservable D hfinite N
  change re ⟪V, PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ = 0
  by_cases hfar : (2 : ℝ) ^ N ≤ lInfinityDist 0 (point a)
  · have h := inner_translate_cumulative_eq_zero_of_lInfinityDist S hfinite N hfar
    simpa only [PhaseAugmented.translateLp_zero, map_zero] using congrArg re h
  · have hnear : lInfinityDist 0 (point a) < (2 ^ N : ℕ) := by
      rw [not_le] at hfar
      exact_mod_cast hfar
    have hnegdist : ((2 ^ N : ℕ) : ℝ) ≤ lInfinityDist 0 (point (-a)) :=
      cutoff_le_dist_neg_point hperiod a ha hnear
    have hnegdist' : (2 : ℝ) ^ N ≤ lInfinityDist 0 (point (-a)) := by
      exact_mod_cast hnegdist
    have hzero := inner_translate_cumulative_eq_zero_of_lInfinityDist
      S hfinite N hnegdist'
    have hrezero : re ⟪V, PhaseAugmented.translateLp D 2 (point (-a)) V⟫_ℂ = 0 := by
      simpa only [PhaseAugmented.translateLp_zero, map_zero] using congrArg re hzero
    have hpoint : PhaseAugmented.translateLp D 2 (-point a) V =
        PhaseAugmented.translateLp D 2 (point (-a)) V := by
      symm
      apply translateLp_eq_of_vertexMod_eq_aux P _ V
      apply Prod.ext <;> simp [vertexMod, point, ZMod.natCast_val]
    rw [← re_inner_translateLp_neg D V (point a), hpoint]
    exact hrezero

/-- Exact large-period zero-atom formula for every fixed finite cumulative
cutoff.  The period is an input translation law, not a spectral period. -/
theorem cumulativeZeroAtom_of_two_mul_cutoff_le_period
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (N : ℕ) (hperiod : 2 * 2 ^ N ≤ period) :
    (period : ℝ) ^ 2 * cumulativeZeroAtom D hfinite period N =
      ‖cumulativeObservable D hfinite N‖ ^ 2 := by
  let V := cumulativeObservable D hfinite N
  have hcov (a : Freq period) (ha : a ≠ 0) :
      re ⟪V, PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ = 0 :=
    re_inner_translate_cumulative_eq_zero_of_ne_of_largePeriod
      S hfinite P N hperiod a ha
  have hsum :
      re ⟪V, ∑ a : Freq period,
        PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ = ‖V‖ ^ 2 := by
    rw [inner_sum, map_sum]
    calc
      (∑ a : Freq period, re ⟪V,
          PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ) =
          re ⟪V, PhaseAugmented.translateLp D 2 (point (0 : Freq period)) V⟫_ℂ := by
        apply Finset.sum_eq_single (0 : Freq period)
        · intro b _hb hb0
          exact hcov b hb0
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      _ = ‖V‖ ^ 2 := by
        rw [show point (0 : Freq period) = (0 : Lattice) by simp [point],
          PhaseAugmented.translateLp_zero]
        exact inner_self_eq_norm_sq V
  have hmode := P.inner_modeOperator (0 : Freq period) V
  rw [AugmentedCutoffSpectral.TranslationPeriod.modeOperator_apply] at hmode
  have hchar (a : Freq period) : frequencyCharacter (0 : Freq period) a = 1 := by
    simp [frequencyCharacter]
  simp only [hchar, one_smul, inner_smul_right] at hmode
  have hc : ((period : ℂ) * (period : ℂ))⁻¹ =
      ((((period : ℝ) * (period : ℝ))⁻¹ : ℝ) : ℂ) := by
    calc
      ((period : ℂ) * (period : ℂ))⁻¹ =
          (((((period : ℝ) * (period : ℝ)) : ℝ) : ℂ))⁻¹ := by
        norm_cast
        exact (Complex.ofReal_inv (((period * period : ℕ) : ℝ))).symm
      _ = ((((period : ℝ) * (period : ℝ))⁻¹ : ℝ) : ℂ) :=
        (Complex.ofReal_inv ((period : ℝ) * (period : ℝ))).symm
  rw [hc] at hmode
  have hscaled := RCLike.re_ofReal_mul
    (((period : ℝ) * (period : ℝ))⁻¹)
    (⟪V, ∑ a : Freq period,
      PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ)
  rw [hsum] at hscaled
  have hreal : ((period : ℝ) * (period : ℝ))⁻¹ * ‖V‖ ^ 2 =
      spectralWeight D (0 : Freq period) V := hscaled.symm.trans hmode
  change (period : ℝ) ^ 2 * spectralWeight D (0 : Freq period) V = ‖V‖ ^ 2
  rw [← hreal]
  have hp : (period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne period)
  field_simp

/-- The explicit Cesàro decay bound, with no hidden factor and the full
cumulative second moment as its norm budget. -/
theorem cumulativeZeroAtom_le_norm_sq_div_period_sq
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (N : ℕ) (hperiod : 2 * 2 ^ N ≤ period) :
    cumulativeZeroAtom D hfinite period N ≤
      ‖cumulativeObservable D hfinite N‖ ^ 2 / (period : ℝ) ^ 2 := by
  have h := cumulativeZeroAtom_of_two_mul_cutoff_le_period S hfinite P N hperiod
  have hp : (0 : ℝ) < period := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne period)
  have hp2 : (0 : ℝ) < (period : ℝ) ^ 2 := sq_pos_of_pos hp
  apply (le_div_iff₀ hp2).mpr
  simpa only [mul_comm] using h.le

end

end SquareIce.Analysis.CumulativeLargePeriodZeroAtom
