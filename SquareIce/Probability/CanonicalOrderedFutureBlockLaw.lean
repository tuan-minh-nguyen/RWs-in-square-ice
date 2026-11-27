/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Ordered whole-path blocks of the canonical exponential clock.
-/
import SquareIce.Probability.CanonicalNaturalFiltration

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FixedTimePoisson.NaturalFiltration

/-- Truncate a shifted count path at a nonnegative lag.  This retains every
coordinate, not merely a finite time grid. -/
noncomputable def truncatePath (d : ℝ≥0) (x : ℝ≥0 → ℕ) : Set.Iic d → ℕ :=
  fun u ↦ x u.1

lemma measurable_truncatePath (d : ℝ≥0) : Measurable (truncatePath d) := by
  exact measurable_pi_lambda _ (fun u ↦ measurable_pi_apply u.1)

/-- Start a fresh increment path at lag `d` inside an existing shifted path. -/
noncomputable def advancePath (d : ℝ≥0) (x : ℝ≥0 → ℕ) : ℝ≥0 → ℕ :=
  fun u ↦ x (d + u) - x d

lemma measurable_advancePath (d : ℝ≥0) : Measurable (advancePath d) := by
  exact measurable_pi_lambda _ (fun u ↦
    (measurable_pi_apply (d + u)).sub (measurable_pi_apply d))

/-- Split the whole past through `s` into the past through `r` and the
entire increment path on the lag interval `[0,s-r]`. -/
noncomputable def splitPastPath {r s : ℝ≥0} (hrs : r ≤ s)
    (x : Set.Iic s → ℕ) : (Set.Iic r → ℕ) × (Set.Iic (s - r) → ℕ) :=
  (fun u ↦ x ⟨u.1, u.2.trans hrs⟩, fun u ↦
    x ⟨r + u.1, by
      calc
        r + u.1 ≤ r + (s - r) := add_le_add_right u.2 r
        _ = s := add_tsub_cancel_of_le hrs⟩ - x ⟨r, hrs⟩)

lemma measurable_splitPastPath {r s : ℝ≥0} (hrs : r ≤ s) :
    Measurable (splitPastPath hrs) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun u ↦
      measurable_pi_apply (⟨u.1, u.2.trans hrs⟩ : Set.Iic s))
  · apply measurable_pi_lambda
    intro u
    exact (measurable_pi_apply (⟨r + u.1, by
      calc
        r + u.1 ≤ r + (s - r) := add_le_add_right u.2 r
        _ = s := add_tsub_cancel_of_le hrs⟩ : Set.Iic s)).sub
      (measurable_pi_apply (⟨r, hrs⟩ : Set.Iic s))

/-- The complete count-increment path between deterministic times `r` and
`s`, indexed by lag in `[0,s-r]`. -/
noncomputable def canonicalBlockPath (r s : ℝ≥0)
    (g : RateTwoClockSpace) : Set.Iic (s - r) → ℕ :=
  truncatePath (s - r) (canonicalFuturePath r g)

/-- The block marginal is the pushforward of the genuine fresh-clock path
law, not a new independence assumption. -/
noncomputable def canonicalBlockPathLaw (r s : ℝ≥0) : Measure (Set.Iic (s - r) → ℕ) :=
  canonicalCountPathLaw.map (truncatePath (s - r))

lemma measurable_canonicalBlockPath (r s : ℝ≥0) :
    Measurable (canonicalBlockPath r s) :=
  (measurable_truncatePath (s - r)).comp (measurable_canonicalFuturePath r)

/-- The two pieces obtained by splitting the past through `s` are exactly the
past through `r` and the literal intermediate block. -/
theorem splitPastPath_canonicalPastPath {r s : ℝ≥0} (hrs : r ≤ s) :
    (fun g ↦ splitPastPath hrs (canonicalPastPath s g)) =
      (fun g ↦ (canonicalPastPath r g, canonicalBlockPath r s g)) := by
  funext g
  apply Prod.ext
  · funext u
    rfl
  · funext u
    rfl

/-- Advancing the shifted path after `r` by `s-r` recovers the shifted path
after `s`.  Natural subtraction is legitimate because the canonical count is
AE monotone; the endpoint identity uses `r + (s-r) = s`. -/
theorem ae_advancePath_canonicalFuturePath {r s : ℝ≥0} (hrs : r ≤ s) :
    (fun g ↦ advancePath (s - r) (canonicalFuturePath r g)) =ᵐ[rateTwoGapLaw]
      canonicalFuturePath s := by
  filter_upwards [ae_monotone_canonicalCount] with g hg
  funext u
  have hrd : r + (s - r) = s := add_tsub_cancel_of_le hrs
  have htime : r + ((s - r) + u) = s + u := by
    rw [← add_assoc, hrd]
  change (count canonicalGap (r + ((s - r) + u)) g - count canonicalGap r g) -
      (count canonicalGap (r + (s - r)) g - count canonicalGap r g) =
    count canonicalGap (s + u) g - count canonicalGap s g
  rw [htime, hrd]
  have hrs' : count canonicalGap r g ≤ count canonicalGap s g := hg hrs
  have hsu : count canonicalGap s g ≤ count canonicalGap (s + u) g :=
    hg (le_add_of_nonneg_right (zero_le : 0 ≤ u))
  omega

/-- The intermediate block has the pushforward fresh-clock path law, with no
finite-dimensional restriction. -/
theorem hasLaw_canonicalBlockPath (r s : ℝ≥0) :
    HasLaw (canonicalBlockPath r s) (canonicalBlockPathLaw r s) rateTwoGapLaw := by
  have htruncate : HasLaw (truncatePath (s - r)) (canonicalBlockPathLaw r s)
      canonicalCountPathLaw :=
    ⟨(measurable_truncatePath (s - r)).aemeasurable, rfl⟩
  exact htruncate.fun_comp (hasLaw_canonicalFuturePath r)

/-- The block starts at zero and its last coordinate is the literal increment
between `r` and `s`, including the endpoint convention. -/
@[simp] theorem canonicalBlockPath_zero (r s : ℝ≥0) (g : RateTwoClockSpace) :
    canonicalBlockPath r s g ⟨0, by simp⟩ = 0 := by
  simp [canonicalBlockPath, truncatePath, canonicalFuturePath]

theorem canonicalBlockPath_end {r s : ℝ≥0} (hrs : r ≤ s) (g : RateTwoClockSpace) :
    canonicalBlockPath r s g ⟨s - r, by simp⟩ =
      count canonicalGap s g - count canonicalGap r g := by
  change count canonicalGap (r + (s - r)) g - count canonicalGap r g = _
  rw [add_tsub_cancel_of_le hrs]

/-- **Ordered three-block whole-path independence.**  The past is independent
of the pair consisting of the complete intermediate block and the complete
future.  This is strictly more than an endpoint increment statement. -/
theorem indepFun_canonicalPastPath_blockPath_futurePath {r s : ℝ≥0} (hrs : r ≤ s) :
    IndepFun (canonicalPastPath r)
      (fun g ↦ (canonicalBlockPath r s g, canonicalFuturePath s g)) rateTwoGapLaw := by
  let F : (ℝ≥0 → ℕ) → (Set.Iic (s - r) → ℕ) × (ℝ≥0 → ℕ) :=
    fun x ↦ (truncatePath (s - r) x, advancePath (s - r) x)
  have hF : Measurable F :=
    (measurable_truncatePath (s - r)).prodMk (measurable_advancePath (s - r))
  have h := (indepFun_canonicalPastPath_canonicalFuturePath r).comp measurable_id hF
  apply h.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_advancePath_canonicalFuturePath hrs] with g hg
  exact congrArg (canonicalBlockPath r s g, ·) hg

/-- The pair formed by the past and the entire intermediate block is also
independent of the future after `s`. -/
theorem indepFun_canonicalPastPath_pair_blockPath_futurePath {r s : ℝ≥0}
    (hrs : r ≤ s) :
    IndepFun (fun g ↦ (canonicalPastPath r g, canonicalBlockPath r s g))
      (canonicalFuturePath s) rateTwoGapLaw := by
  have h := (indepFun_canonicalPastPath_canonicalFuturePath s).comp
    (measurable_splitPastPath hrs) measurable_id
  change IndepFun (fun g ↦ splitPastPath hrs (canonicalPastPath s g))
    (canonicalFuturePath s) rateTwoGapLaw at h
  rwa [splitPastPath_canonicalPastPath hrs] at h

/-- The two disjoint open-ended path blocks are independent: every coordinate
of the intermediate interval is independent of every coordinate after `s`. -/
theorem indepFun_canonicalBlockPath_futurePath {r s : ℝ≥0} (hrs : r ≤ s) :
    IndepFun (canonicalBlockPath r s) (canonicalFuturePath s) rateTwoGapLaw := by
  have h := (indepFun_canonicalPastPath_pair_blockPath_futurePath hrs).comp
    measurable_snd measurable_id
  simpa only [Function.comp_def, id_eq] using h

/-- Exact joint law of the past, the entire ordered intermediate path and the
entire subsequent future.  The past marginal remains its genuine coupled
pushforward law, while the other two factors are fresh-clock path laws. -/
theorem hasLaw_canonicalPastPath_blockPath_futurePath {r s : ℝ≥0} (hrs : r ≤ s) :
    HasLaw (fun g ↦ (canonicalPastPath r g, canonicalBlockPath r s g,
      canonicalFuturePath s g))
      ((canonicalPastPathLaw r).prod
        ((canonicalBlockPathLaw r s).prod canonicalCountPathLaw)) rateTwoGapLaw := by
  have hpair : HasLaw (fun g ↦ (canonicalBlockPath r s g, canonicalFuturePath s g))
      ((canonicalBlockPathLaw r s).prod canonicalCountPathLaw) rateTwoGapLaw :=
    (indepFun_canonicalBlockPath_futurePath hrs).hasLaw_prod
      (hasLaw_canonicalBlockPath r s) (hasLaw_canonicalFuturePath s)
  exact (indepFun_canonicalPastPath_blockPath_futurePath hrs).hasLaw_prod
    (hasLaw_canonicalPastPath r) hpair

/-- The same entire intermediate block for the AE cadlag realization. -/
noncomputable def realizedBlockPath (r s : ℝ≥0)
    (g : RateTwoClockSpace) : Set.Iic (s - r) → ℕ :=
  truncatePath (s - r) (realizedFuturePath r g)

theorem ae_canonicalBlockPath_eq_realizedBlockPath (r s : ℝ≥0) :
    canonicalBlockPath r s =ᵐ[rateTwoGapLaw] realizedBlockPath r s := by
  filter_upwards [ae_canonicalFuturePath_eq_realizedFuturePath r] with g hg
  exact congrArg (truncatePath (s - r)) hg

/-- Exact ordered three-block product law for the actual AE cadlag clock. -/
theorem hasLaw_realizedPastPath_blockPath_futurePath {r s : ℝ≥0} (hrs : r ≤ s) :
    HasLaw (fun g ↦ (realizedPastPath r g, realizedBlockPath r s g,
      realizedFuturePath s g))
      ((canonicalPastPathLaw r).prod
        ((canonicalBlockPathLaw r s).prod canonicalCountPathLaw)) rateTwoGapLaw := by
  apply (hasLaw_canonicalPastPath_blockPath_futurePath hrs).congr
  filter_upwards [ae_canonicalPastPath_eq_realizedPastPath r,
    ae_canonicalBlockPath_eq_realizedBlockPath r s,
    ae_canonicalFuturePath_eq_realizedFuturePath s] with g hgP hgB hgF
  exact (congrArg₂ (fun p bf ↦ (p, bf.1, bf.2))
    hgP (congrArg₂ (·, ·) hgB hgF)).symm

/-- Ordered whole-path independence for the actual AE cadlag realization. -/
theorem indepFun_realizedPastPath_blockPath_futurePath {r s : ℝ≥0} (hrs : r ≤ s) :
    IndepFun (realizedPastPath r)
      (fun g ↦ (realizedBlockPath r s g, realizedFuturePath s g)) rateTwoGapLaw :=
  (indepFun_canonicalPastPath_blockPath_futurePath hrs).congr
    (ae_canonicalPastPath_eq_realizedPastPath r)
    (by
      filter_upwards [ae_canonicalBlockPath_eq_realizedBlockPath r s,
        ae_canonicalFuturePath_eq_realizedFuturePath s] with g hgB hgF
      exact congrArg₂ (·, ·) hgB hgF)

end SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks
