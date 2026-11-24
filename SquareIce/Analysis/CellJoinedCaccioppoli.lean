import SquareIce.Analysis.CellMoserSourceAbsorption

/-!
# Finite-cell cutoff energy and a source-driven exponent recurrence

For a finite conductance graph, testing the negative graph-Laplacian equation
with `η² f` gives an exact energy identity for `η f`. Its only error is the
ordered cutoff-defect sum. Symmetry and nonnegativity bound that defect by the
usual cutoff-drift energy. We apply this to the literal boundary-identified
rectangular cell, including its doubled boundary mass and both copies of every
positive bond.

The second part rewrites the moment on the right of the existing joined-cell
source-absorption estimate as a genuine lower-exponent bond moment. Thus the
half-power energy at exponent `n` is bounded by a source-square multiple of the
bond moment at exponent `n - 1`. The source equation and its bound remain
hypotheses. No nonzero-stream generator identification, Sobolev inequality,
statistical cell estimate, scale iteration, `qhtail`, Moser conclusion, or QIP
is asserted.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The ordered conductance energy. Every unordered bond occurs in both
orientations, exactly as in the conductance matrix on the joined cell. -/
def orderedDirichletEnergy (c : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, c x y * (f y - f x) ^ 2

/-- The exact product defect left by testing with `η² f`. -/
def orderedCutoffDefect (c : ι → ι → ℝ) (f η : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, c x y * f x * f y * (η y - η x) ^ 2

/-- The cutoff-drift energy used to dominate the signed product defect. -/
def orderedCutoffDrift (c : ι → ι → ℝ) (f η : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2

private def cutoffTestPairing (c : ι → ι → ℝ) (f η : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, c x y * (f y - f x) *
    (η y ^ 2 * f y - η x ^ 2 * f x)

private lemma cutoffTestPairing_eq_energy_sub_defect
    (c : ι → ι → ℝ) (f η : ι → ℝ) :
    cutoffTestPairing c f η =
      orderedDirichletEnergy c (fun x => η x * f x) - orderedCutoffDefect c f η := by
  unfold cutoffTestPairing orderedDirichletEnergy orderedCutoffDefect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

private lemma cutoffTestPairing_eq_two_source
    (c : ι → ι → ℝ) (f η S : ι → ℝ)
    (hc : ∀ x y, c x y = c y x)
    (hsource : ∀ x, (∑ y, c x y * (f x - f y)) = S x) :
    cutoffTestPairing c f η = 2 * ∑ x, S x * η x ^ 2 * f x := by
  let A : ℝ := ∑ x, ∑ y, c x y * (f x - f y) * (η x ^ 2 * f x)
  have hsourceA : (∑ x, S x * η x ^ 2 * f x) = A := by
    unfold A
    apply Finset.sum_congr rfl
    intro x _
    rw [← hsource x]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hfirst :
      (∑ x, ∑ y, c x y * (f y - f x) * (η y ^ 2 * f y)) = A := by
    unfold A
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hc]
  have hsecond :
      (∑ x, ∑ y, c x y * (f y - f x) * (η x ^ 2 * f x)) = -A := by
    unfold A
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hsplit : cutoffTestPairing c f η =
      (∑ x, ∑ y, c x y * (f y - f x) * (η y ^ 2 * f y)) -
        ∑ x, ∑ y, c x y * (f y - f x) * (η x ^ 2 * f x) := by
    unfold cutoffTestPairing
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hfirst, hsecond, ← hsourceA]
  ring

/-- Exact finite-graph cutoff identity. The source convention is the negative
graph Laplacian `S x = ∑ y, c x y * (f x - f y)`, so its sign is visible. -/
theorem orderedDirichletEnergy_cutoff_eq
    (c : ι → ι → ℝ) (f η S : ι → ℝ)
    (hc : ∀ x y, c x y = c y x)
    (hsource : ∀ x, (∑ y, c x y * (f x - f y)) = S x) :
    orderedDirichletEnergy c (fun x => η x * f x) =
      2 * (∑ x, S x * η x ^ 2 * f x) + orderedCutoffDefect c f η := by
  have htest := cutoffTestPairing_eq_two_source c f η S hc hsource
  have henergy := cutoffTestPairing_eq_energy_sub_defect c f η
  rw [htest] at henergy
  linarith

private lemma orderedCutoffDrift_swap
    (c : ι → ι → ℝ) (f η : ι → ℝ)
    (hc : ∀ x y, c x y = c y x) :
    (∑ x, ∑ y, c x y * f y ^ 2 * (η y - η x) ^ 2) =
      orderedCutoffDrift c f η := by
  unfold orderedCutoffDrift
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hc]
  ring

private lemma orderedCutoffDefect_le_drift
    (c : ι → ι → ℝ) (f η : ι → ℝ)
    (hc : ∀ x y, c x y = c y x)
    (hcnonneg : ∀ x y, 0 ≤ c x y) :
    orderedCutoffDefect c f η ≤ orderedCutoffDrift c f η := by
  have hpoint (x y : ι) :
      2 * (c x y * f x * f y * (η y - η x) ^ 2) ≤
        c x y * (f x ^ 2 + f y ^ 2) * (η y - η x) ^ 2 := by
    have hab : 2 * f x * f y ≤ f x ^ 2 + f y ^ 2 := by
      nlinarith [sq_nonneg (f x - f y)]
    have hmul := mul_le_mul_of_nonneg_left hab
      (mul_nonneg (hcnonneg x y) (sq_nonneg (η y - η x)))
    calc
      2 * (c x y * f x * f y * (η y - η x) ^ 2) =
          (c x y * (η y - η x) ^ 2) * (2 * f x * f y) := by ring
      _ ≤ (c x y * (η y - η x) ^ 2) * (f x ^ 2 + f y ^ 2) := hmul
      _ = c x y * (f x ^ 2 + f y ^ 2) * (η y - η x) ^ 2 := by ring
  have hsum : 2 * orderedCutoffDefect c f η ≤
      (∑ x, ∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) +
        ∑ x, ∑ y, c x y * f y ^ 2 * (η y - η x) ^ 2 := by
    calc
      2 * orderedCutoffDefect c f η =
          ∑ x, ∑ y, 2 * (c x y * f x * f y * (η y - η x) ^ 2) := by
            unfold orderedCutoffDefect
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
      _ ≤ ∑ x, ∑ y, c x y * (f x ^ 2 + f y ^ 2) * (η y - η x) ^ 2 := by
            apply Finset.sum_le_sum
            intro x _
            apply Finset.sum_le_sum
            intro y _
            exact hpoint x y
      _ = (∑ x, ∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) +
            ∑ x, ∑ y, c x y * f y ^ 2 * (η y - η x) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro y _
            ring
  rw [orderedCutoffDrift_swap c f η hc] at hsum
  change orderedCutoffDefect c f η ≤ orderedCutoffDrift c f η
  change 2 * orderedCutoffDefect c f η ≤
    orderedCutoffDrift c f η + orderedCutoffDrift c f η at hsum
  linarith

/-- Finite-graph Caccioppoli inequality with the signed source pairing kept on
the right. No absolute-value estimate or nonnegative-source premise is hidden. -/
theorem orderedDirichletEnergy_cutoff_le
    (c : ι → ι → ℝ) (f η S : ι → ℝ)
    (hc : ∀ x y, c x y = c y x)
    (hcnonneg : ∀ x y, 0 ≤ c x y)
    (hsource : ∀ x, (∑ y, c x y * (f x - f y)) = S x) :
    orderedDirichletEnergy c (fun x => η x * f x) ≤
      2 * (∑ x, S x * η x ^ 2 * f x) + orderedCutoffDrift c f η := by
  rw [orderedDirichletEnergy_cutoff_eq c f η S hc hsource]
  have hdefect := orderedCutoffDefect_le_drift c f η hc hcnonneg
  linarith

/-- Caccioppoli estimate on the literal joined rectangular cell. The premise
is the signed source equation for its actual mass-weighted generator. -/
theorem joinedDirichletEnergy_cutoff_le
    (U : Rect) (f η S : JoinedVertex U → ℝ)
    (hsource : ∀ x,
      -joinedWeight U x * generatorIncrement (joinedGenerator U) f x = S x) :
    orderedDirichletEnergy (joinedConductance U) (fun x => η x * f x) ≤
      2 * (∑ x, S x * η x ^ 2 * f x) +
        orderedCutoffDrift (joinedConductance U) f η := by
  apply orderedDirichletEnergy_cutoff_le _ _ _ _
    (joinedConductance_comm U) (joinedConductance_nonneg U)
  intro x
  have hmass (y : JoinedVertex U) :
      joinedWeight U x * joinedGenerator U x y =
        massConductance (joinedWeight U) (joinedConductance U) x y -
          if x = y then
            ∑ z, massConductance (joinedWeight U) (joinedConductance U) x z
          else 0 := by
    exact mass_mul_conductanceGenerator _ _ (joinedWeight_ne_zero U) x y
  calc
    (∑ y, joinedConductance U x y * (f x - f y)) =
        ∑ y, -(joinedWeight U x * joinedGenerator U x y * (f y - f x)) := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hxy : x = y
          · subst y
            simp
          · have hm := hmass y
            simp [massConductance, hxy] at hm
            rw [← hm]
            ring
    _ = -(∑ y, joinedWeight U x * joinedGenerator U x y * (f y - f x)) := by
          rw [Finset.sum_neg_distrib]
    _ = -joinedWeight U x * generatorIncrement (joinedGenerator U) f x := by
          unfold generatorIncrement
          rw [Finset.mul_sum]
          simp_rw [neg_mul]
          rw [Finset.sum_neg_distrib]
          apply congrArg (fun t : ℝ => -t)
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = S x := hsource x

/-! ## Lower-exponent form of the existing source absorption -/

/-- The lower-exponent endpoint moment paired with the half-power energy at
`n`. Its summands use `n - 1`, with natural subtraction intentional at zero. -/
def bondShiftLowerMoment (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ z : Bool × Edge U, edgeWeight U z.2 *
    ((shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1)) ^ 2 +
      (shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2)

/-- Elementary endpoint absorption, retaining both endpoints of every actual
positive cell bond and both copies supplied by `Bool × Edge U`. -/
theorem bondShiftMomentSum_le_two_lowerMoment
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    bondShiftMomentSum U n b f ≤ 2 * bondShiftLowerMoment U n b f := by
  unfold bondShiftMomentSum bondShiftLowerMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hsq : (shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) +
      shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2 ≤
      2 * ((shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1)) ^ 2 +
        (shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2) := by
    nlinarith [sq_nonneg
      (shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) -
        shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1))]
  have hmul := mul_le_mul_of_nonneg_left hsq (edgeWeight_pos U z.2).le
  calc
    _ = edgeWeight U z.2 *
        (shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1) +
          shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2 := rfl
    _ ≤ edgeWeight U z.2 *
        (2 * ((shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1)) ^ 2 +
          (shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2)) := hmul
    _ = _ := by ring

/-- One-step finite-cell energy recurrence. At exponent `n`, the literal
joined-cell half-power bond energy is bounded by `8 n² β²` times the actual
bond moment at exponent `n - 1`. The same joined generator, source field and
source bound must satisfy the displayed Euler-source identity. -/
theorem bondHalfPowerSum_le_eight_source_sq_mul_lowerMoment
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv n b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U n b f B) :
    bondHalfPowerSum U n b f ≤
      8 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftLowerMoment U n b f := by
  have habs := bondHalfPowerSum_le_four_source_sq_mul_shiftMoment_of_generator
    U n hb (joinedGenerator U) (joinedGenerator_offDiag_nonneg U)
    (joinedGenerator_row U) (joinedGenerator_col U) f B hB
    (weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U n b f) hqjoin
  have hlower := bondShiftMomentSum_le_two_lowerMoment U n b f
  calc
    bondHalfPowerSum U n b f ≤
        4 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftMomentSum U n b f := habs
    _ ≤ 4 * (n : ℝ) ^ 2 * β ^ 2 * (2 * bondShiftLowerMoment U n b f) := by
      exact mul_le_mul_of_nonneg_left hlower (by positivity)
    _ = 8 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftLowerMoment U n b f := by ring

#print axioms orderedDirichletEnergy_cutoff_eq
#print axioms orderedDirichletEnergy_cutoff_le
#print axioms joinedDirichletEnergy_cutoff_le
#print axioms bondShiftMomentSum_le_two_lowerMoment
#print axioms bondHalfPowerSum_le_eight_source_sq_mul_lowerMoment

end

end SquareIce.CellGrid.Rect
