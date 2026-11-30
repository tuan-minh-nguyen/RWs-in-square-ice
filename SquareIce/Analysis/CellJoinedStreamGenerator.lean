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
  rw [orderedBondIndicator_swap a b x y, orderedBondIndicator_swap b a x y,
    orderedBondIndicator_swap b c x y, orderedBondIndicator_swap c b x y,
    orderedBondIndicator_swap c d x y, orderedBondIndicator_swap d c x y,
    orderedBondIndicator_swap d a x y, orderedBondIndicator_swap a d x y]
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
  unfold joinedPlaquetteRate
  rw [cycleRate_skew _ _ _ _ x y, cycleRate_skew _ _ _ _ x y]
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
  calc
    _ = ∑ x, ∑ y,
        (joinedWeight U x * offDiag (joinedGenerator U) x y *
          halfPowerIncrementSq n b (f y) (f x) +
        joinedStreamRate U g x y * halfPowerIncrementSq n b (f y) (f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact hterm x y
    _ = _ := by
      simp only [Finset.sum_add_distrib, joinedStreamRate_halfPower_cancel, add_zero]

/-- Exact unnormalized skew pairing of a single oriented plaquette. -/
private lemma cycleRate_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c d : ι) (v f : ι → ℝ) :
    (∑ x, ∑ y, cycleRate a b c d x y * (v x * f y)) =
      v a * f b - v b * f a + (v b * f c - v c * f b) +
      (v c * f d - v d * f c) + (v d * f a - v a * f d) := by
  simp only [cycleRate, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_orderedBondIndicator_mul]

/-- The skew part contributes exactly the difference of the two stream forms,
with the cell area restored. -/
theorem joinedStreamRate_pairing (U : Rect) (g : Face U → ℝ)
    (v f : JoinedVertex U → ℝ) :
    -(∑ x, ∑ y, joinedStreamRate U g x y * (v x * f y)) =
      area U * (streamForm U g
        (gradient U (fun x => v (copyVertex U true x)))
        (gradient U (fun x => f (copyVertex U true x))) -
      streamForm U g
        (gradient U (fun x => v (copyVertex U false x)))
        (gradient U (fun x => f (copyVertex U false x)))) := by
  classical
  have hsum : (∑ x, ∑ y, joinedStreamRate U g x y * (v x * f y)) =
      ∑ z : Face U, g z *
        ((∑ x, ∑ y, joinedPlaquetteRate U true z x y * (v x * f y)) -
         ∑ x, ∑ y, joinedPlaquetteRate U false z x y * (v x * f y)) := by
    unfold joinedStreamRate
    simp_rw [Finset.sum_mul]
    calc
      _ = ∑ x, ∑ z : Face U, ∑ y,
          (g z * (joinedPlaquetteRate U true z x y -
            joinedPlaquetteRate U false z x y)) * (v x * f y) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ z : Face U, ∑ x, ∑ y,
          (g z * (joinedPlaquetteRate U true z x y -
            joinedPlaquetteRate U false z x y)) * (v x * f y) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp_rw [mul_assoc, sub_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib]
  have hside (t : Bool) :
      area U * streamForm U g
        (gradient U (fun x => v (copyVertex U t x)))
        (gradient U (fun x => f (copyVertex U t x))) =
      -(∑ z : Face U, g z *
        (∑ x, ∑ y, joinedPlaquetteRate U t z x y * (v x * f y))) := by
    unfold streamForm
    have hcoeff : area U * (-(2 / area U)) = -2 := by
      field_simp [area_ne_zero U]
    rw [← mul_assoc, hcoeff, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [joinedPlaquetteRate, cycleRate_pairing, faceA, faceB,
      gradient_h, gradient_v]
    ring
  calc
    _ = -(∑ z : Face U, g z *
          (∑ x, ∑ y, joinedPlaquetteRate U true z x y * (v x * f y))) +
        ∑ z : Face U, g z *
          (∑ x, ∑ y, joinedPlaquetteRate U false z x y * (v x * f y)) := by
      rw [hsum]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by rw [mul_sub, hside true, hside false]; ring

private lemma joinedGenerator_pairing_term (U : Rect)
    (v f : JoinedVertex U → ℝ) (x y : JoinedVertex U) :
    joinedWeight U x * v x * (joinedGenerator U x y * (f y - f x)) =
      joinedConductance U x y * (v x * (f y - f x)) := by
  by_cases hxy : x = y
  · subst y
    simp
  · have h : joinedWeight U x * joinedGenerator U x y =
        joinedConductance U x y := by
      unfold joinedGenerator
      rw [mass_mul_conductanceGenerator _ _ (joinedWeight_ne_zero U)]
      simp [massConductance, hxy]
    calc
      _ = (joinedWeight U x * joinedGenerator U x y) *
          (v x * (f y - f x)) := by ring
      _ = _ := by rw [h]

/-- The symmetric generator pairing is the weighted sum of both cell
gradient pairings. The common boundary is not constrained to zero. -/
theorem joinedGenerator_pairing_eq (U : Rect)
    (v f : JoinedVertex U → ℝ) :
    -(∑ x, joinedWeight U x * v x *
        generatorIncrement (joinedGenerator U) f x) =
      area U * (edgeInner U
        (gradient U (fun x => v (copyVertex U true x)))
        (gradient U (fun x => f (copyVertex U true x))) +
      edgeInner U
        (gradient U (fun x => v (copyVertex U false x)))
        (gradient U (fun x => f (copyVertex U false x)))) := by
  classical
  unfold generatorIncrement
  simp_rw [Finset.mul_sum, joinedGenerator_pairing_term]
  unfold joinedConductance
  simp_rw [Finset.sum_mul]
  have hs :
      (∑ x, ∑ y, ∑ z : Bool × Edge U,
        (edgeWeight U z.2 *
          bondIndicator (copyVertex U z.1 (leftEndpoint U z.2))
            (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
              (v x * (f y - f x))) =
      ∑ z : Bool × Edge U, edgeWeight U z.2 *
        (v (copyVertex U z.1 (leftEndpoint U z.2)) *
          (f (copyVertex U z.1 (rightEndpoint U z.2)) -
            f (copyVertex U z.1 (leftEndpoint U z.2))) +
         v (copyVertex U z.1 (rightEndpoint U z.2)) *
          (f (copyVertex U z.1 (leftEndpoint U z.2)) -
            f (copyVertex U z.1 (rightEndpoint U z.2)))) := by
    calc
      _ = ∑ x, ∑ z : Bool × Edge U, ∑ y,
          (edgeWeight U z.2 *
            bondIndicator (copyVertex U z.1 (leftEndpoint U z.2))
              (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
                (v x * (f y - f x)) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ z : Bool × Edge U, ∑ x, ∑ y,
          (edgeWeight U z.2 *
            bondIndicator (copyVertex U z.1 (leftEndpoint U z.2))
              (copyVertex U z.1 (rightEndpoint U z.2)) x y) *
                (v x * (f y - f x)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [sum_bondIndicator_mul _ _ (fun x y => v x * (f y - f x))
          (fun x => by simp)]
  rw [hs, ← Finset.sum_neg_distrib, Fintype.sum_prod_type, Fintype.sum_bool]
  unfold edgeInner
  have hn (a b : ℝ) : area U * ((area U)⁻¹ * a + (area U)⁻¹ * b) = a + b := by
    field_simp [area_ne_zero U]
  rw [hn]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    simp only [gradient_eq_endpoints]
    ring
  · apply Finset.sum_congr rfl
    intro e _
    simp only [gradient_eq_endpoints]
    ring

/-- The full nonzero-stream matrix realizes the exact two-copy bilinear
form of the manuscript, with the minus and plus signs on the correct copies. -/
theorem joinedStreamGenerator_pairing_eq (U : Rect) (g : Face U → ℝ)
    (v f : JoinedVertex U → ℝ) :
    -(∑ x, joinedWeight U x * v x *
        generatorIncrement (joinedStreamGenerator U g) f x) =
      area U *
        (edgeInner U (gradient U (fun x => v (copyVertex U true x)))
          (gradient U (fun x => f (copyVertex U true x))) +
         streamForm U g (gradient U (fun x => v (copyVertex U true x)))
          (gradient U (fun x => f (copyVertex U true x))) +
         (edgeInner U (gradient U (fun x => v (copyVertex U false x)))
          (gradient U (fun x => f (copyVertex U false x))) -
          streamForm U g (gradient U (fun x => v (copyVertex U false x)))
          (gradient U (fun x => f (copyVertex U false x))))) := by
  have hterm (x y : JoinedVertex U) :
      joinedWeight U x * v x *
        (joinedStreamGenerator U g x y * (f y - f x)) =
      joinedWeight U x * v x * (joinedGenerator U x y * (f y - f x)) +
      joinedStreamRate U g x y * (v x * f y) -
      joinedStreamRate U g x y * (v x * f x) := by
    calc
      _ = (joinedWeight U x * joinedStreamGenerator U g x y) *
          (v x * (f y - f x)) := by ring
      _ = _ := by rw [mass_mul_joinedStreamGenerator]; ring
  have hzero (x : JoinedVertex U) :
      (∑ y, joinedStreamRate U g x y * (v x * f x)) = 0 := by
    rw [← Finset.sum_mul, joinedStreamRate_row, zero_mul]
  have he :
      (∑ x, joinedWeight U x * v x *
          generatorIncrement (joinedStreamGenerator U g) f x) =
        (∑ x, joinedWeight U x * v x *
          generatorIncrement (joinedGenerator U) f x) +
        ∑ x, ∑ y, joinedStreamRate U g x y * (v x * f y) := by
    unfold generatorIncrement
    simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hzero, sub_zero]
  rw [he, neg_add, joinedGenerator_pairing_eq, joinedStreamRate_pairing]
  ring

end

end SquareIce.CellGrid.Rect
