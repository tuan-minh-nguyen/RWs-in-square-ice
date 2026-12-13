import SquareIce.Analysis.JoinedCell.MoserIteration
import SquareIce.Analysis.JoinedCell.Qjoin

set_option warningAsError true

/-!
# The signed plaquette contribution to the joined generator

The skew coefficient of each plaquette is its oriented four-edge
circulation. The plus copy has sign one and the minus copy sign minus one.
Both use the common boundary vertex when the edge touches the boundary.

We verify the row and column identities and cancellation of the skew part
in every symmetric half-power sum. The geometric bound of the physical skew coefficient by the symmetric
conductance is stated under unit adjacent-face differences; no such bound
is assumed for arbitrary face data.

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
  simp only [and_comm]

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
      Finset.sum_add_distrib, hzero, Finset.sum_const_zero, sub_zero]
  rw [he, neg_add, joinedGenerator_pairing_eq, joinedStreamRate_pairing]
  ring


/-! Regroup the plaquette circulation by actual positive edges. This
retains the boundary identification even when a side has length one. -/

private def o3Bottom (U : Rect) (z : Face U) : Edge U :=
  Sum.inl (z.1, z.2.castSucc)

private def o3Top (U : Rect) (z : Face U) : Edge U :=
  Sum.inl (z.1, z.2.succ)

private def o3Left (U : Rect) (z : Face U) : Edge U :=
  Sum.inr (z.1.castSucc, z.2)

private def o3Right (U : Rect) (z : Face U) : Edge U :=
  Sum.inr (z.1.succ, z.2)

private def o3FaceBondSign (U : Rect) (z : Face U) (e : Edge U) : ℝ :=
  (if e = o3Bottom U z then 1 else 0) +
  (if e = o3Right U z then 1 else 0) -
  (if e = o3Top U z then 1 else 0) -
  (if e = o3Left U z then 1 else 0)

/-- Signed sum of the incident plaquette heights on a positive cell edge. -/
def cellEdgeCirculation (U : Rect) (g : Face U → ℝ) (e : Edge U) : ℝ :=
  ∑ z : Face U, g z * o3FaceBondSign U z e

private def o3CopyBondSkew (U : Rect) (s : Bool) (e : Edge U)
    (x y : JoinedVertex U) : ℝ :=
  orderedBondIndicator (copyVertex U s (leftEndpoint U e))
      (copyVertex U s (rightEndpoint U e)) x y -
  orderedBondIndicator (copyVertex U s (rightEndpoint U e))
      (copyVertex U s (leftEndpoint U e)) x y

/-- Opposite signed contributions of the two copies of the same edge. -/
def joinedBondSkew (U : Rect) (e : Edge U) (x y : JoinedVertex U) : ℝ :=
  o3CopyBondSkew U true e x y - o3CopyBondSkew U false e x y

private lemma o3_sum_edge_selector (U : Rect) (F : Edge U → ℝ) (a : Edge U) :
    (∑ e : Edge U, (if e = a then (1 : ℝ) else 0) * F e) = F a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro e _ he
    simp [he]
  · simp

/-- Exact regrouping by positive lattice edge, with no geometric hypothesis
on the stream field and no removal of boundary contributions. -/
theorem joinedStreamRate_eq_sum_edgeCirculation (U : Rect) (g : Face U → ℝ)
    (x y : JoinedVertex U) :
    joinedStreamRate U g x y =
      ∑ e : Edge U, cellEdgeCirculation U g e * joinedBondSkew U e x y := by
  classical
  unfold joinedStreamRate cellEdgeCirculation
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hcycle :
      joinedPlaquetteRate U true z x y - joinedPlaquetteRate U false z x y =
        joinedBondSkew U (o3Bottom U z) x y +
        joinedBondSkew U (o3Right U z) x y -
        joinedBondSkew U (o3Top U z) x y -
        joinedBondSkew U (o3Left U z) x y := by
    unfold joinedPlaquetteRate cycleRate joinedBondSkew o3CopyBondSkew
      o3Bottom o3Right o3Top o3Left
    simp only [leftEndpoint, rightEndpoint]
    ring
  rw [hcycle]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold o3FaceBondSign
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    o3_sum_edge_selector]

private lemma o3_sum_face_selector (U : Rect) (g : Face U → ℝ) (a : Face U) :
    (∑ z : Face U, g z * (if z = a then (1 : ℝ) else 0)) = g a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- On a horizontal edge of weight one the incident circulation is exactly
the difference of the two adjacent face values. -/
theorem cellEdgeCirculation_horizontal (U : Rect) (g : Face U → ℝ)
    (i : Fin U.m) (j : Fin (U.n + 1)) (hj0 : 0 < j.val) (hj : j.val < U.n) :
    cellEdgeCirculation U g (Sum.inl (i,j)) =
      g (i, ⟨j.val, hj⟩) - g (i, ⟨j.val - 1, by omega⟩) := by
  classical
  let hi : Face U := (i, ⟨j.val, hj⟩)
  let lo : Face U := (i, ⟨j.val - 1, by omega⟩)
  have hb (z : Face U) :
      (Sum.inl (i,j) : Edge U) = o3Bottom U z ↔ z = hi := by
    constructor
    · intro h
      have he : (i,j) = (z.1,z.2.castSucc) := Sum.inl.inj h
      apply Prod.ext
      · exact (congrArg Prod.fst he).symm
      · apply Fin.ext
        exact (congrArg (fun a : HEdge U => a.2.val) he).symm
    · intro h
      subst z
      apply congrArg Sum.inl
      apply Prod.ext
      · rfl
      · apply Fin.ext
        rfl
  have ht (z : Face U) :
      (Sum.inl (i,j) : Edge U) = o3Top U z ↔ z = lo := by
    constructor
    · intro h
      have he : (i,j) = (z.1,z.2.succ) := Sum.inl.inj h
      apply Prod.ext
      · exact (congrArg Prod.fst he).symm
      · apply Fin.ext
        have hz := congrArg (fun a : HEdge U => a.2.val) he
        change j.val = z.2.val + 1 at hz
        change z.2.val = j.val - 1
        omega
    · intro h
      subst z
      apply congrArg Sum.inl
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change j.val = j.val - 1 + 1
        omega
  have hr (z : Face U) : (Sum.inl (i,j) : Edge U) ≠ o3Right U z := by
    simp [o3Right]
  have hl (z : Face U) : (Sum.inl (i,j) : Edge U) ≠ o3Left U z := by
    simp [o3Left]
  change cellEdgeCirculation U g (Sum.inl (i,j)) = g hi - g lo
  unfold cellEdgeCirculation o3FaceBondSign
  simp_rw [hb, ht, hr, hl]
  simp only [if_false, add_zero, sub_zero, mul_sub, Finset.sum_sub_distrib]
  rw [o3_sum_face_selector, o3_sum_face_selector]

/-- The vertical circulation uses the left face minus the right face, in
accord with counterclockwise plaquette orientation. -/
theorem cellEdgeCirculation_vertical (U : Rect) (g : Face U → ℝ)
    (i : Fin (U.m + 1)) (j : Fin U.n) (hi0 : 0 < i.val) (hi : i.val < U.m) :
    cellEdgeCirculation U g (Sum.inr (i,j)) =
      g (⟨i.val - 1, by omega⟩, j) - g (⟨i.val, hi⟩, j) := by
  classical
  let right : Face U := (⟨i.val, hi⟩, j)
  let left : Face U := (⟨i.val - 1, by omega⟩, j)
  have hl (z : Face U) :
      (Sum.inr (i,j) : Edge U) = o3Left U z ↔ z = right := by
    constructor
    · intro h
      have he : (i,j) = (z.1.castSucc,z.2) := Sum.inr.inj h
      apply Prod.ext
      · apply Fin.ext
        exact (congrArg (fun a : VEdge U => a.1.val) he).symm
      · exact (congrArg Prod.snd he).symm
    · intro h
      subst z
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        rfl
      · rfl
  have hr (z : Face U) :
      (Sum.inr (i,j) : Edge U) = o3Right U z ↔ z = left := by
    constructor
    · intro h
      have he : (i,j) = (z.1.succ,z.2) := Sum.inr.inj h
      apply Prod.ext
      · apply Fin.ext
        have hz := congrArg (fun a : VEdge U => a.1.val) he
        change i.val = z.1.val + 1 at hz
        change z.1.val = i.val - 1
        omega
      · exact (congrArg Prod.snd he).symm
    · intro h
      subst z
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change i.val = i.val - 1 + 1
        omega
      · rfl
  have hb (z : Face U) : (Sum.inr (i,j) : Edge U) ≠ o3Bottom U z := by
    simp [o3Bottom]
  have ht (z : Face U) : (Sum.inr (i,j) : Edge U) ≠ o3Top U z := by
    simp [o3Top]
  change cellEdgeCirculation U g (Sum.inr (i,j)) = g left - g right
  unfold cellEdgeCirculation o3FaceBondSign
  simp_rw [hb, ht, hr, hl]
  simp only [if_false, zero_add, sub_zero, mul_sub, Finset.sum_sub_distrib]
  rw [o3_sum_face_selector, o3_sum_face_selector]

private lemma o3_indicator_sub_abs_le {P Q : Prop} [Decidable P] [Decidable Q] :
    |(if P then (1 : ℝ) else 0) - (if Q then 1 else 0)| ≤
      if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma o3_copyBondSkew_abs_le (U : Rect) (s : Bool) (e : Edge U)
    (x y : JoinedVertex U) :
    |o3CopyBondSkew U s e x y| ≤
      bondIndicator (copyVertex U s (leftEndpoint U e))
        (copyVertex U s (rightEndpoint U e)) x y := by
  unfold o3CopyBondSkew orderedBondIndicator bondIndicator
  exact o3_indicator_sub_abs_le

private lemma o3_joinedBondSkew_abs_le (U : Rect) (e : Edge U)
    (x y : JoinedVertex U) :
    |joinedBondSkew U e x y| ≤
      bondIndicator (copyVertex U true (leftEndpoint U e))
        (copyVertex U true (rightEndpoint U e)) x y +
      bondIndicator (copyVertex U false (leftEndpoint U e))
        (copyVertex U false (rightEndpoint U e)) x y := by
  unfold joinedBondSkew
  calc
    _ ≤ |o3CopyBondSkew U true e x y| + |o3CopyBondSkew U false e x y| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (o3CopyBondSkew U true e x y) (-o3CopyBondSkew U false e x y)
    _ ≤ _ := add_le_add (o3_copyBondSkew_abs_le U true e x y)
      (o3_copyBondSkew_abs_le U false e x y)

/-- A completely identified boundary edge has no skew contribution, even
if its adjacent height is arbitrarily large. -/
theorem joinedBondSkew_zero_of_boundary (U : Rect) (e : Edge U)
    (ha : onBoundary U (leftEndpoint U e))
    (hb : onBoundary U (rightEndpoint U e)) (x y : JoinedVertex U) :
    joinedBondSkew U e x y = 0 := by
  simp [joinedBondSkew, o3CopyBondSkew, copyVertex, ha, hb]

private lemma o3_boundary_of_edgeWeight_ne_one (U : Rect) (e : Edge U)
    (he : edgeWeight U e ≠ 1) :
    onBoundary U (leftEndpoint U e) ∧ onBoundary U (rightEndpoint U e) := by
  cases e with
  | inl e =>
    have h : e.2.val = 0 ∨ e.2.val = U.n := by
      by_contra hn
      apply he
      change coordWeight U.n e.2 = 1
      unfold coordWeight
      rw [if_neg hn]
    exact ⟨Or.inr (Or.inr h), Or.inr (Or.inr h)⟩
  | inr e =>
    have h : e.1.val = 0 ∨ e.1.val = U.m := by
      by_contra hn
      apply he
      change coordWeight U.m e.1 = 1
      unfold coordWeight
      rw [if_neg hn]
    rcases h with h | h
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr (Or.inl h), Or.inr (Or.inl h)⟩

/-- The bound from unit adjacent-face differences holds on every full-weight
edge. Half-weight edges are handled separately by exact boundary cancellation. -/
theorem cellEdgeCirculation_abs_le_of_adjacent_faces (U : Rect) (g : Face U → ℝ)
    (hg : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w - g z| ≤ 1)
    (e : Edge U) (he : edgeWeight U e = 1) :
    |cellEdgeCirculation U g e| ≤ 1 := by
  cases e with
  | inl e =>
    rcases e with ⟨i,j⟩
    have hJ : ¬ (j.val = 0 ∨ j.val = U.n) := by
      intro h
      have hh : edgeWeight U (Sum.inl (i,j)) = (1 : ℝ) / 2 := by
        change coordWeight U.n j = (1 : ℝ) / 2
        unfold coordWeight
        rw [if_pos h]
      linarith
    have hjlt := j.isLt
    have hj0 : 0 < j.val := by omega
    have hj : j.val < U.n := by omega
    rw [cellEdgeCirculation_horizontal U g i j hj0 hj]
    exact hg (i, ⟨j.val - 1, by omega⟩) (i, ⟨j.val, hj⟩)
      (Or.inl ⟨rfl, by change j.val - 1 + 1 = j.val; omega⟩)
  | inr e =>
    rcases e with ⟨i,j⟩
    have hI : ¬ (i.val = 0 ∨ i.val = U.m) := by
      intro h
      have hh : edgeWeight U (Sum.inr (i,j)) = (1 : ℝ) / 2 := by
        change coordWeight U.m i = (1 : ℝ) / 2
        unfold coordWeight
        rw [if_pos h]
      linarith
    have hilt := i.isLt
    have hi0 : 0 < i.val := by omega
    have hi : i.val < U.m := by omega
    rw [cellEdgeCirculation_vertical U g i j hi0 hi, abs_sub_comm]
    exact hg (⟨i.val - 1, by omega⟩, j) (⟨i.val, hi⟩, j)
      (Or.inr ⟨rfl, by change i.val - 1 + 1 = i.val; omega⟩)

/-- The geometric conductance bound of Lemma lem:cell.maximum.
Only the unit adjacent-face differences from eq:masked.gradient.identity
are required; neither the height maximum nor an interior-size restriction
is used. The proof treats every edge of the actual joined graph. -/
theorem joinedStreamRate_abs_le_of_adjacent_faces (U : Rect) (g : Face U → ℝ)
    (hg : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w - g z| ≤ 1)
    (x y : JoinedVertex U) :
    |joinedStreamRate U g x y| ≤ joinedConductance U x y := by
  classical
  rw [joinedStreamRate_eq_sum_edgeCirculation]
  calc
    _ ≤ ∑ e : Edge U, |cellEdgeCirculation U g e * joinedBondSkew U e x y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Edge U,
        (edgeWeight U e *
          bondIndicator (copyVertex U true (leftEndpoint U e))
            (copyVertex U true (rightEndpoint U e)) x y +
         edgeWeight U e *
          bondIndicator (copyVertex U false (leftEndpoint U e))
            (copyVertex U false (rightEndpoint U e)) x y) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : edgeWeight U e = 1
      · rw [abs_mul, he, one_mul, one_mul]
        calc
          _ ≤ 1 * |joinedBondSkew U e x y| :=
            mul_le_mul_of_nonneg_right
              (cellEdgeCirculation_abs_le_of_adjacent_faces U g hg e he) (abs_nonneg _)
          _ ≤ _ := by
            rw [one_mul]
            exact o3_joinedBondSkew_abs_le U e x y
      · obtain ⟨ha,hb⟩ := o3_boundary_of_edgeWeight_ne_one U e he
        rw [joinedBondSkew_zero_of_boundary U e ha hb x y, mul_zero, abs_zero]
        exact add_nonneg
          (mul_nonneg (edgeWeight_pos U e).le (bondIndicator_nonneg _ _ _ _))
          (mul_nonneg (edgeWeight_pos U e).le (bondIndicator_nonneg _ _ _ _))
    _ = joinedConductance U x y := by
      unfold joinedConductance
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

/-- Nonnegative physical off-diagonal rates from the literal local
masked-gradient bound on the face field. -/
theorem joinedStreamGenerator_offDiag_nonneg_of_adjacent_faces
    (U : Rect) (g : Face U → ℝ)
    (hg : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w - g z| ≤ 1)
    (x y : JoinedVertex U) (hxy : x ≠ y) :
    0 ≤ joinedStreamGenerator U g x y :=
  joinedStreamGenerator_offDiag_nonneg_of_bound U g
    (fun a b _ => joinedStreamRate_abs_le_of_adjacent_faces U g hg a b) x y hxy

end

end SquareIce.CellGrid.Rect
