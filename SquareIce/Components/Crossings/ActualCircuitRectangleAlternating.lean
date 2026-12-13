import SquareIce.Components.Crossings.ActualCircuitRectangleArcs

/-!
# Arbitrary even families of alternating rectangle arcs

We interleave indexed positive and negative crossing arcs.  The geometric
inputs are the two within-pair start inequalities and the inequality from each
negative start to the next positive start.  Actual signed-agreement paths and
contiguous rectangle infixes are retained literally.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components

/-- Starts in the order `positive 0, negative 0, positive 1, negative 1, ...`. -/
noncomputable def rectangleAlternatingStarts {k : ℕ} (zPlus zMinus : Fin k → ℤ × ℤ) :
    Fin (2 * k) → ℤ × ℤ :=
  fun i => if (i : ℕ) % 2 = 0 then
    zPlus ⟨(i : ℕ) / 2, by omega⟩
  else
    zMinus ⟨(i : ℕ) / 2, by omega⟩

/-- The pairwise inequalities between consecutive positive and negative starts
make the interleaved starts strictly increasing on the rectangle side. -/
theorem strictMono_rectangleAlternatingStarts {x : ℤ × ℤ} {d : Fin 4}
    {k : ℕ} {zPlus zMinus : Fin k → ℤ × ℤ}
    (hpm : ∀ i : Fin k,
      crossingOrder d (zPlus i - x) < crossingOrder d (zMinus i - x))
    (hmp : ∀ j : ℕ, ∀ hj : j + 1 < k,
      crossingOrder d (zMinus ⟨j, Nat.lt_of_succ_lt hj⟩ - x) <
        crossingOrder d (zPlus ⟨j + 1, hj⟩ - x)) :
    StrictMono (fun i => crossingOrder d (rectangleAlternatingStarts zPlus zMinus i - x)) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have hiBound : (i : ℕ) < 2 * k + 1 := i.isLt
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi | hi
      · have hnext : ((i : ℕ) + 1) % 2 ≠ 0 := by omega
        have hdiv : ((i : ℕ) + 1) / 2 = (i : ℕ) / 2 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, rectangleAlternatingStarts]
        rw [if_pos hi, if_neg hnext]
        simp only [hdiv]
        exact hpm ⟨(i : ℕ) / 2, by omega⟩
      · have hi0 : (i : ℕ) % 2 ≠ 0 := by omega
        have hnext : ((i : ℕ) + 1) % 2 = 0 := by omega
        have hdiv : ((i : ℕ) + 1) / 2 = (i : ℕ) / 2 + 1 := by omega
        have hj : (i : ℕ) / 2 + 1 < k + 1 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, rectangleAlternatingStarts]
        rw [if_neg hi0, if_pos hnext]
        simp only [hdiv]
        exact hmp ((i : ℕ) / 2) hj

/-- Indexed positive and negative actual crossings with interlaced starts form
an ordered alternating family of length `2 * k`, including the empty family. -/
theorem hasOrderedCrossings_alternating {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}
    {d : Fin 4} {k : ℕ} {zPlus zMinus : Fin k → ℤ × ℤ}
    (hplus : ∀ i : Fin k, CrossesFrom (SignedAgreementPath h) x n d 1 (zPlus i))
    (hminus : ∀ i : Fin k, CrossesFrom (SignedAgreementPath h) x n d (-1) (zMinus i))
    (hpm : ∀ i : Fin k,
      crossingOrder d (zPlus i - x) < crossingOrder d (zMinus i - x))
    (hmp : ∀ j : ℕ, ∀ hj : j + 1 < k,
      crossingOrder d (zMinus ⟨j, Nat.lt_of_succ_lt hj⟩ - x) <
        crossingOrder d (zPlus ⟨j + 1, hj⟩ - x)) :
    HasOrderedCrossings h x n d 1 (2 * k) := by
  refine ⟨rectangleAlternatingStarts zPlus zMinus,
    strictMono_rectangleAlternatingStarts hpm hmp, ?_⟩
  intro i
  by_cases hi : (i : ℕ) % 2 = 0
  · simpa only [hi, if_true, rectangleAlternatingStarts] using
      hplus ⟨(i : ℕ) / 2, by omega⟩
  · simpa only [hi, if_false, rectangleAlternatingStarts] using
      hminus ⟨(i : ℕ) / 2, by omega⟩

/-- Cut every positive and negative crossing from its own literal contiguous
infix of an actual signed-agreement path, then interleave all `2 * k` arcs. -/
theorem hasOrderedCrossings_alternating_of_signedAgreementPaths
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4} {k : ℕ}
    {zPlus zMinus wPlus wMinus : Fin k → ℤ × ℤ}
    {γplus γminus arcPlus arcMinus : Fin k → List (ℤ × ℤ)}
    (hp : ∀ i, SignedAgreementPath h 1 (γplus i))
    (hm : ∀ i, SignedAgreementPath h (-1) (γminus i))
    (hplus : ∀ i, arcPlus i <:+: γplus i)
    (hminus : ∀ i, arcMinus i <:+: γminus i)
    (hheadPlus : ∀ i, (arcPlus i).head? = some (zPlus i))
    (hlastPlus : ∀ i, (arcPlus i).getLast? = some (wPlus i))
    (hstartPlus : ∀ i, crossingProgress d (zPlus i - x) = crossingStart n d)
    (hendPlus : ∀ i, crossingProgress d (wPlus i - x) = crossingStart n d + (n : ℤ))
    (hsupportPlus : ∀ i v, v ∈ arcPlus i →
      Components.integerToPlane v ∈ crossingRectangle x n d)
    (hheadMinus : ∀ i, (arcMinus i).head? = some (zMinus i))
    (hlastMinus : ∀ i, (arcMinus i).getLast? = some (wMinus i))
    (hstartMinus : ∀ i, crossingProgress d (zMinus i - x) = crossingStart n d)
    (hendMinus : ∀ i, crossingProgress d (wMinus i - x) = crossingStart n d + (n : ℤ))
    (hsupportMinus : ∀ i v, v ∈ arcMinus i →
      Components.integerToPlane v ∈ crossingRectangle x n d)
    (hpm : ∀ i : Fin k,
      crossingOrder d (zPlus i - x) < crossingOrder d (zMinus i - x))
    (hmp : ∀ j : ℕ, ∀ hj : j + 1 < k,
      crossingOrder d (zMinus ⟨j, Nat.lt_of_succ_lt hj⟩ - x) <
        crossingOrder d (zPlus ⟨j + 1, hj⟩ - x)) :
    HasOrderedCrossings h x n d 1 (2 * k) := by
  apply hasOrderedCrossings_alternating (zPlus := zPlus) (zMinus := zMinus)
  · intro i
    exact crossesFrom_of_signedAgreementPath_infix (hp i) (hplus i)
      (hheadPlus i) (hlastPlus i) (hstartPlus i) (hendPlus i) (hsupportPlus i)
  · intro i
    exact crossesFrom_of_signedAgreementPath_infix (hm i) (hminus i)
      (hheadMinus i) (hlastMinus i) (hstartMinus i) (hendMinus i) (hsupportMinus i)
  · exact hpm
  · exact hmp

/-- Any even ordered family charges the published rectangle crossing count;
the finite-side threshold is handled by `le_orderedCrossingCount_iff`. -/
theorem two_mul_le_orderedCrossingCount {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {n : ℕ}
    {d : Fin 4} {k : ℕ} (hm : HasOrderedCrossings h x n d 1 (2 * k)) :
    2 * k ≤ orderedCrossingCount h x n d :=
  (le_orderedCrossingCount_iff h x n d k).mpr hm

/-- The corresponding bound for the actual full-plane environment counter. -/
theorem two_mul_le_actualOrderedCrossingZ {ω : Environment} {x : ℤ × ℤ} {t : ℝ}
    {d : Fin 4} {k : ℕ}
    (hm : HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d 1 (2 * k)) :
    2 * k ≤ actualOrderedCrossingZ ω x t d :=
  two_mul_le_orderedCrossingCount hm

end SquareIce.OrderedRectangleCrossings
