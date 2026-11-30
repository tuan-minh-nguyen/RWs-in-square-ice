import SquareIce.Analysis.CellJoinedMoserIteration
import SquareIce.Analysis.CellJoinedQjoin

set_option warningAsError true

/-!
# The signed plaquette contribution to the joined generator

The skew coefficient of each plaquette is its oriented four-edge
circulation. The plus copy has sign one and the minus copy sign minus one.
Both use the common boundary vertex when the edge touches the boundary.

We verify the row and column identities and cancellation of the skew part
in every symmetric half-power sum. The bound of the physical skew
coefficient by the symmetric conductance remains a separate geometric
statement. No such bound is assumed for arbitrary face data.

Source: paper/main.tex, Lemma lem:cell.maximum, Step 1.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce.CellMoserConvex

noncomputable section

private def cycleRate {ι : Type*} [DecidableEq ι]
    (a b c d x y : ι) : ℝ :=
  orderedBondIndicator a b x y - orderedBondIndicator b a x y +
  (orderedBondIndicator b c x y - orderedBondIndicator c b x y) +
  (orderedBondIndicator c d x y - orderedBondIndicator d c x y) +
  (orderedBondIndicator d a x y - orderedBondIndicator a d x y)

private lemma orderedBondIndicator_swap {ι : Type*} [DecidableEq ι]
    (a b x y : ι) :
    orderedBondIndicator a b y x = orderedBondIndicator b a x y := by
  unfold orderedBondIndicator
  rw [and_comm (y = a) (x = b)]

private lemma cycleRate_skew {ι : Type*} [DecidableEq ι]
    (a b c d x y : ι) :
    cycleRate a b c d y x = -cycleRate a b c d x y := by
  unfold cycleRate
  simp only [orderedBondIndicator_swap]
  ring

private lemma sum_orderedBondIndicator_row {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a b x : ι) :
    (∑ y, orderedBondIndicator a b x y) = if x = a then 1 else 0 := by
  classical
  by_cases hx : x = a
  · simp [orderedBondIndicator, hx]
  · simp [orderedBondIndicator, hx]

private lemma cycleRate_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d x : ι) :
    (∑ y, cycleRate a b c d x y) = 0 := by
  unfold cycleRate
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_orderedBondIndicator_row]
  ring

/-- The four vertices in counterclockwise order in the actual joined graph. -/
def joinedPlaquetteRate (U : Rect) (s : Bool) (z : Face U)
    (x y : JoinedVertex U) : ℝ :=
  cycleRate
    (copyVertex U s (z.1.castSucc, z.2.castSucc))
    (copyVertex U s (z.1.succ, z.2.castSucc))
    (copyVertex U s (z.1.succ, z.2.succ))
    (copyVertex U s (z.1.castSucc, z.2.succ)) x y

/-- The signed contribution of all plaquettes on both copies. -/
def joinedStreamRate (U : Rect) (g : Face U → ℝ)
    (x y : JoinedVertex U) : ℝ :=
  ∑ z : Face U, g z *
    (joinedPlaquetteRate U true z x y - joinedPlaquetteRate U false z x y)

theorem joinedStreamRate_skew (U : Rect) (g : Face U → ℝ)
    (x y : JoinedVertex U) :
    joinedStreamRate U g y x = -joinedStreamRate U g x y := by
  unfold joinedStreamRate
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [joinedPlaquetteRate, cycleRate_skew]
  ring

theorem joinedStreamRate_row (U : Rect) (g : Face U → ℝ)
    (x : JoinedVertex U) :
    (∑ y, joinedStreamRate U g x y) = 0 := by
  unfold joinedStreamRate
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [joinedPlaquetteRate, cycleRate_row, sub_self, mul_zero]

theorem joinedStreamRate_col (U : Rect) (g : Face U → ℝ)
    (y : JoinedVertex U) :
    (∑ x, joinedStreamRate U g x y) = 0 := by
  have h : (∑ x, joinedStreamRate U g x y) =
      ∑ x, -joinedStreamRate U g y x := by
    apply Finset.sum_congr rfl
    intro x _
    exact joinedStreamRate_skew U g y x
  rw [h, Finset.sum_neg_distrib, joinedStreamRate_row, neg_zero]

/-- Candidate nonzero-stream generator with the manuscript's masses. -/
def joinedStreamGenerator (U : Rect) (g : Face U → ℝ)
    (x y : JoinedVertex U) : ℝ :=
  joinedGenerator U x y + (joinedWeight U x)⁻¹ * joinedStreamRate U g x y

theorem joinedStreamGenerator_row (U : Rect) (g : Face U → ℝ)
    (x : JoinedVertex U) :
    (∑ y, joinedStreamGenerator U g x y) = 0 := by
  unfold joinedStreamGenerator
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, joinedGenerator_row,
    joinedStreamRate_row, mul_zero, add_zero]

private lemma mass_mul_joinedStreamGenerator (U : Rect) (g : Face U → ℝ)
    (x y : JoinedVertex U) :
    joinedWeight U x * joinedStreamGenerator U g x y =
      joinedWeight U x * joinedGenerator U x y + joinedStreamRate U g x y := by
  unfold joinedStreamGenerator
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (joinedWeight_ne_zero U x), one_mul]

theorem joinedStreamGenerator_col (U : Rect) (g : Face U → ℝ)
    (y : JoinedVertex U) :
    (∑ x, joinedWeight U x * joinedStreamGenerator U g x y) = 0 := by
  simp_rw [mass_mul_joinedStreamGenerator]
  rw [Finset.sum_add_distrib, joinedGenerator_col, joinedStreamRate_col, add_zero]

/-- The remaining local geometric bound is precisely sufficient for positive
off-diagonal rates; it does not require bounded stream values themselves. -/
theorem joinedStreamGenerator_offDiag_nonneg_of_bound
    (U : Rect) (g : Face U → ℝ)
    (h : ∀ x y, x ≠ y →
      |joinedStreamRate U g x y| ≤ joinedConductance U x y)
    (x y : JoinedVertex U) (hxy : x ≠ y) :
    0 ≤ joinedStreamGenerator U g x y := by
  by_contra! hn
  have hneg := mul_neg_of_pos_of_neg (joinedWeight_pos U x) hn
  rw [mass_mul_joinedStreamGenerator] at hneg
  have he : joinedWeight U x * joinedGenerator U x y =
      joinedConductance U x y := by
    unfold joinedGenerator
    rw [mass_mul_conductanceGenerator _ _ (joinedWeight_ne_zero U)]
    simp [massConductance, hxy]
  rw [he] at hneg
  have hs := neg_le_abs (joinedStreamRate U g x y)
  linarith [h x y hxy]

private lemma joinedStreamRate_halfPower_cancel (U : Rect) (g : Face U → ℝ)
    (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    (∑ x, ∑ y, joinedStreamRate U g x y *
      halfPowerIncrementSq n b (f y) (f x)) = 0 := by
  let A : ℝ := ∑ x, ∑ y, joinedStreamRate U g x y *
    halfPowerIncrementSq n b (f y) (f x)
  have he : A = -A := by
    calc
      A = ∑ x, ∑ y, joinedStreamRate U g y x *
          halfPowerIncrementSq n b (f x) (f y) := by
        dsimp [A]
        exact Finset.sum_comm
      _ = -A := by
        dsimp [A]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro y _
        rw [joinedStreamRate_skew U g x y, halfPowerIncrementSq_comm n b (f x) (f y)]
        ring
  change A = 0
  linarith

/-- The physical skew part cancels in the symmetric half-power sum for
every exponent and every field, independently of its rate bound. -/
theorem weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum
    (U : Rect) (g : Face U → ℝ) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) :
    weightedHalfPowerSum n b (joinedWeight U)
      (offDiag (joinedStreamGenerator U g)) f =
        2 * bondHalfPowerSum U n b f := by
  rw [← weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U n b f]
  have hterm (x y : JoinedVertex U) :
      joinedWeight U x * offDiag (joinedStreamGenerator U g) x y *
          halfPowerIncrementSq n b (f y) (f x) =
        joinedWeight U x * offDiag (joinedGenerator U) x y *
          halfPowerIncrementSq n b (f y) (f x) +
        joinedStreamRate U g x y * halfPowerIncrementSq n b (f y) (f x) := by
    by_cases hxy : x = y
    · subst y
      simp [halfPowerIncrementSq]
    · rw [offDiag_of_ne _ hxy, offDiag_of_ne _ hxy,
        mass_mul_joinedStreamGenerator]
      ring
  unfold weightedHalfPowerSum
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [joinedStreamRate_halfPower_cancel, add_zero]

end

end SquareIce.CellGrid.Rect
