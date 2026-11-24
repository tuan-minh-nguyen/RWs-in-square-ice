import SquareIce.Analysis.CellJoinedCaccioppoli

/-!
# Degree-controlled cutoff localization on the joined finite cell

This module sharpens the finite-graph Caccioppoli inequality by estimating its
cutoff drift using the actual conductance degree and vertex mass. A cutoff
jump bound is imposed only on pairs of positive conductance. Thus zero
conductances are not replaced by a positive graph normalization, and unequal
conductances and masses remain in the statement.

For the literal boundary-identified cell, the ordinary ordered Dirichlet energy
of the shifted `n`-th power is exactly twice `bondHalfPowerSum`. Combining this
identity with Wave 72's source absorption gives the same energy directly in
terms of the lower-exponent endpoint moment. These are finite-cell cutoff and
energy-recurrence estimates only: no scale Sobolev iteration, nonzero-stream
generator identification, statistical cell estimate, `qmax`, or QIP is claimed.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The actual conductance degree at a vertex; no unit-degree normalization. -/
def conductanceDegree (c : ι → ι → ℝ) (x : ι) : ℝ :=
  ∑ y, c x y

/-- The unnormalized vertex second moment for an arbitrary positive or
nonnegative mass field. -/
def orderedVertexMoment (m f : ι → ℝ) : ℝ :=
  ∑ x, m x * f x ^ 2

/-- Cutoff drift is controlled by the conductance degree and the vertex second
moment. The hypothesis on `η` is local: it is required only across a pair of
strictly positive conductance. -/
theorem orderedCutoffDrift_le_degree_moment
    (c : ι → ι → ℝ) (m : ι → ℝ) (f η : ι → ℝ) (κ δ : ℝ)
    (hc : ∀ x y, 0 ≤ c x y)
    (hdegree : ∀ x, conductanceDegree c x ≤ κ * m x)
    (hη : ∀ x y, 0 < c x y → (η y - η x) ^ 2 ≤ δ ^ 2) :
    orderedCutoffDrift c f η ≤ δ ^ 2 * κ * orderedVertexMoment m f := by
  have hpoint (x y : ι) :
      c x y * f x ^ 2 * (η y - η x) ^ 2 ≤
        δ ^ 2 * f x ^ 2 * c x y := by
    by_cases hzero : c x y = 0
    · simp [hzero]
    · have hpos : 0 < c x y := lt_of_le_of_ne (hc x y) (Ne.symm hzero)
      have hj := mul_le_mul_of_nonneg_left (hη x y hpos) (sq_nonneg (f x))
      have hj' := mul_le_mul_of_nonneg_left hj (hc x y)
      nlinarith
  have hrow (x : ι) :
      (∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) ≤
        δ ^ 2 * f x ^ 2 * conductanceDegree c x := by
    calc
      (∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) ≤
          ∑ y, δ ^ 2 * f x ^ 2 * c x y := by
        exact Finset.sum_le_sum (fun y _ => hpoint x y)
      _ = δ ^ 2 * f x ^ 2 * conductanceDegree c x := by
        unfold conductanceDegree
        rw [Finset.mul_sum]
  have hrow' (x : ι) :
      (∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) ≤
        δ ^ 2 * κ * (m x * f x ^ 2) := by
    calc
      (∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) ≤
          δ ^ 2 * f x ^ 2 * conductanceDegree c x := hrow x
      _ ≤ δ ^ 2 * f x ^ 2 * (κ * m x) := by
        exact mul_le_mul_of_nonneg_left (hdegree x)
          (mul_nonneg (sq_nonneg δ) (sq_nonneg (f x)))
      _ = δ ^ 2 * κ * (m x * f x ^ 2) := by ring
  unfold orderedCutoffDrift orderedVertexMoment
  calc
    (∑ x, ∑ y, c x y * f x ^ 2 * (η y - η x) ^ 2) ≤
        ∑ x, δ ^ 2 * κ * (m x * f x ^ 2) := by
      exact Finset.sum_le_sum (fun x _ => hrow' x)
    _ = δ ^ 2 * κ * ∑ x, m x * f x ^ 2 := by
      rw [Finset.mul_sum]

/-- Degree-controlled form of the finite-conductance Caccioppoli estimate.
The signed source pairing is retained exactly. -/
theorem orderedDirichletEnergy_cutoff_le_degree_moment
    (c : ι → ι → ℝ) (m : ι → ℝ) (f η S : ι → ℝ) (κ δ : ℝ)
    (hcomm : ∀ x y, c x y = c y x)
    (hc : ∀ x y, 0 ≤ c x y)
    (hdegree : ∀ x, conductanceDegree c x ≤ κ * m x)
    (hη : ∀ x y, 0 < c x y → (η y - η x) ^ 2 ≤ δ ^ 2)
    (hsource : ∀ x, (∑ y, c x y * (f x - f y)) = S x) :
    orderedDirichletEnergy c (fun x => η x * f x) ≤
      2 * (∑ x, S x * η x ^ 2 * f x) +
        δ ^ 2 * κ * orderedVertexMoment m f := by
  have hbase := orderedDirichletEnergy_cutoff_le c f η S hcomm hc hsource
  have hdrift := orderedCutoffDrift_le_degree_moment
    c m f η κ δ hc hdegree hη
  linarith

private lemma half_le_coordWeight {N : ℕ} (i : Fin (N + 1)) :
    1 / 2 ≤ coordWeight N i := by
  unfold coordWeight
  split <;> norm_num

private lemma quarter_le_vertexWeight (U : Rect) (x : Vertex U) :
    1 / 4 ≤ vertexWeight U x := by
  have h₁ := half_le_coordWeight x.1
  have h₂ := half_le_coordWeight x.2
  have hx₁ : 0 ≤ coordWeight U.m x.1 := (coordWeight_pos _).le
  have hx₂ : 0 ≤ coordWeight U.n x.2 := (coordWeight_pos _).le
  have hmul := mul_le_mul h₁ h₂ (by norm_num) hx₁
  unfold vertexWeight
  norm_num at hmul ⊢
  exact hmul

private lemma quarter_le_joinedWeight (U : Rect) (x : JoinedVertex U) :
    1 / 4 ≤ joinedWeight U x := by
  cases x with
  | inl x =>
      by_cases hx : onBoundary U x
      · have h := quarter_le_vertexWeight U x
        simp only [joinedWeight, hx, if_true]
        linarith
      · simpa [joinedWeight, hx] using quarter_le_vertexWeight U x
  | inr x => exact quarter_le_vertexWeight U x.1

private lemma bondIndicator_le_one {α : Type*} [DecidableEq α]
    (a b x y : α) : bondIndicator a b x y ≤ 1 := by
  unfold bondIndicator
  split <;> norm_num

/-- A deliberately crude finite degree/mass constant. It proves applicability
on every joined cell; it is not a scale-uniform or sharp local degree bound. -/
def joinedFiniteDegreeMassConstant (U : Rect) : ℝ :=
  4 * (Fintype.card (JoinedVertex U) : ℝ) *
    (Fintype.card (Bool × Edge U) : ℝ)

private lemma joinedConductance_le_card (U : Rect) (x y : JoinedVertex U) :
    joinedConductance U x y ≤ (Fintype.card (Bool × Edge U) : ℝ) := by
  unfold joinedConductance
  calc
    (∑ z : Bool × Edge U, edgeWeight U z.2 *
      bondIndicator
        (copyVertex U z.1 (leftEndpoint U z.2))
        (copyVertex U z.1 (rightEndpoint U z.2)) x y) ≤
        ∑ _z : Bool × Edge U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro z _
      have hw := edgeWeight_le_one U z.2
      have hi := bondIndicator_le_one
        (copyVertex U z.1 (leftEndpoint U z.2))
        (copyVertex U z.1 (rightEndpoint U z.2)) x y
      have hw0 := (edgeWeight_pos U z.2).le
      nlinarith
    _ = (Fintype.card (Bool × Edge U) : ℝ) := by simp

/-- The explicit finite constant dominates the actual joined conductance degree
in units of the literal joined mass, including at every zero-conductance pair. -/
theorem joinedDegree_le_finiteDegreeMassConstant_mul_weight
    (U : Rect) (x : JoinedVertex U) :
    conductanceDegree (joinedConductance U) x ≤
      joinedFiniteDegreeMassConstant U * joinedWeight U x := by
  have hdegree : conductanceDegree (joinedConductance U) x ≤
      (Fintype.card (JoinedVertex U) : ℝ) *
        (Fintype.card (Bool × Edge U) : ℝ) := by
    unfold conductanceDegree
    calc
      (∑ y, joinedConductance U x y) ≤
          ∑ _y : JoinedVertex U, (Fintype.card (Bool × Edge U) : ℝ) := by
        exact Finset.sum_le_sum (fun y _ => joinedConductance_le_card U x y)
      _ = (Fintype.card (JoinedVertex U) : ℝ) *
          (Fintype.card (Bool × Edge U) : ℝ) := by simp
  have hK : 0 ≤ (Fintype.card (JoinedVertex U) : ℝ) *
      (Fintype.card (Bool × Edge U) : ℝ) := by positivity
  have hweight := quarter_le_joinedWeight U x
  calc
    conductanceDegree (joinedConductance U) x ≤
        (Fintype.card (JoinedVertex U) : ℝ) *
          (Fintype.card (Bool × Edge U) : ℝ) := hdegree
    _ = ((Fintype.card (JoinedVertex U) : ℝ) *
          (Fintype.card (Bool × Edge U) : ℝ)) * 1 := by ring
    _ ≤ ((Fintype.card (JoinedVertex U) : ℝ) *
          (Fintype.card (Bool × Edge U) : ℝ)) *
          (4 * joinedWeight U x) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hK
    _ = joinedFiniteDegreeMassConstant U * joinedWeight U x := by
      unfold joinedFiniteDegreeMassConstant
      ring

/-- The degree/mass comparison and positive-conductance cutoff jumps are kept
explicit for the actual joined cell, including its doubled boundary mass. -/
theorem joinedDirichletEnergy_cutoff_le_degree_moment
    (U : Rect) (f η S : JoinedVertex U → ℝ) (κ δ : ℝ)
    (hdegree : ∀ x, conductanceDegree (joinedConductance U) x ≤
      κ * joinedWeight U x)
    (hη : ∀ x y, 0 < joinedConductance U x y →
      (η y - η x) ^ 2 ≤ δ ^ 2)
    (hsource : ∀ x,
      -joinedWeight U x * generatorIncrement (joinedGenerator U) f x = S x) :
    orderedDirichletEnergy (joinedConductance U) (fun x => η x * f x) ≤
      2 * (∑ x, S x * η x ^ 2 * f x) +
        δ ^ 2 * κ * orderedVertexMoment (joinedWeight U) f := by
  have hbase := joinedDirichletEnergy_cutoff_le U f η S hsource
  have hdrift := orderedCutoffDrift_le_degree_moment
    (joinedConductance U) (joinedWeight U) f η κ δ
    (joinedConductance_nonneg U) hdegree hη
  linarith

/-- Cutoff localization with the explicit finite degree/mass constant supplied
by the native cell. Only the signed source equation and local cutoff jumps
remain as hypotheses; the constant is not asserted to be scale-uniform. -/
theorem joinedDirichletEnergy_cutoff_le_finiteDegreeMassConstant
    (U : Rect) (f η S : JoinedVertex U → ℝ) (δ : ℝ)
    (hη : ∀ x y, 0 < joinedConductance U x y →
      (η y - η x) ^ 2 ≤ δ ^ 2)
    (hsource : ∀ x,
      -joinedWeight U x * generatorIncrement (joinedGenerator U) f x = S x) :
    orderedDirichletEnergy (joinedConductance U) (fun x => η x * f x) ≤
      2 * (∑ x, S x * η x ^ 2 * f x) +
        δ ^ 2 * joinedFiniteDegreeMassConstant U *
          orderedVertexMoment (joinedWeight U) f := by
  exact joinedDirichletEnergy_cutoff_le_degree_moment U f η S
    (joinedFiniteDegreeMassConstant U) δ
    (joinedDegree_le_finiteDegreeMassConstant_mul_weight U) hη hsource

/-- Ordinary graph Dirichlet energy of the shifted half-power function is the
literal two-copy positive-bond half-power energy, up to the exact factor two. -/
theorem orderedDirichletEnergy_joined_halfPower
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    orderedDirichletEnergy (joinedConductance U)
      (fun x => shift b (f x) ^ n) = 2 * bondHalfPowerSum U n b f := by
  rw [← weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum]
  unfold orderedDirichletEnergy weightedHalfPowerSum halfPowerIncrementSq
  simp_rw [offDiag_joinedGenerator,
    mass_mul_offDiagRate _ _ (joinedWeight_ne_zero U)]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : x = y
  · subst y
    simp [massConductance]
  · simp [massConductance, hxy]

/-- The native half-power source budget in ordinary nonconstant-conductance
Dirichlet-energy form. All signed Euler/source hypotheses are unchanged. -/
theorem orderedDirichletEnergy_joined_halfPower_le_sixteen_source_sq_mul_lowerMoment
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv n b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U n b f B) :
    orderedDirichletEnergy (joinedConductance U)
      (fun x => shift b (f x) ^ n) ≤
        16 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftLowerMoment U n b f := by
  rw [orderedDirichletEnergy_joined_halfPower]
  have h := bondHalfPowerSum_le_eight_source_sq_mul_lowerMoment
    U n hb f B hB hqjoin
  calc
    2 * bondHalfPowerSum U n b f ≤
        2 * (8 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftLowerMoment U n b f) := by
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 16 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftLowerMoment U n b f := by ring

#print axioms conductanceDegree
#print axioms orderedVertexMoment
#print axioms orderedCutoffDrift_le_degree_moment
#print axioms orderedDirichletEnergy_cutoff_le_degree_moment
#print axioms joinedFiniteDegreeMassConstant
#print axioms joinedDegree_le_finiteDegreeMassConstant_mul_weight
#print axioms joinedDirichletEnergy_cutoff_le_degree_moment
#print axioms joinedDirichletEnergy_cutoff_le_finiteDegreeMassConstant
#print axioms orderedDirichletEnergy_joined_halfPower
#print axioms orderedDirichletEnergy_joined_halfPower_le_sixteen_source_sq_mul_lowerMoment

end

end SquareIce.CellGrid.Rect
