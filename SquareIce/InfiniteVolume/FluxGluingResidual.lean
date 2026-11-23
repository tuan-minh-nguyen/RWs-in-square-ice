import SquareIce.InfiniteVolume.StationaryCellFlux

/-!
# Exact geometric residual identity for boundary-glued cell fluxes

This file keeps the global stream operator, the minimizing cell fields, and the
physical glued flux separate.  The residual normalization is
`R = ν⁻¹ (J - K F)`, as in `FiniteCell.residual`.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance fluxResidualNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fluxResidualNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- Minimizing potential component of the actual rectangular cell problem. -/
def localGradient (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  WithLp.fst (localPrimalMinimizer U ν hν g P)

/-- Minimizing residual `R_Q = ν⁻¹(J_Q-K_QF_Q)`. -/
def localResidual (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  residual ν (Rect.streamOperator U g) (localPrimalMinimizer U ν hν g P)

/-- The local algebraic identity, before any geometric gluing. -/
theorem local_residual_identity (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    ν • localGradient U ν hν g P +
          Rect.streamOperator U g (localGradient U ν hν g P) -
        localFlux U ν hν g P =
      ν • (localGradient U ν hν g P - localResidual U ν hν g P) := by
  have hν0 : ν ≠ 0 := hν.ne'
  unfold localGradient localResidual localFlux FiniteCell.residual
  simp only [smul_sub, smul_smul]
  rw [mul_inv_cancel₀ hν0, one_smul]
  simp only [one_smul]
  abel

/-- On horizontal cell boundaries the minimizing potential component is the
constant horizontal datum: the zero-boundary gradient has zero tangential
component. -/
theorem localGradient_horizontal_boundary (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) (e : Rect.HEdge U)
    (he : e.2.val = 0 ∨ e.2.val = U.n) :
    localGradient U ν hν g P (Sum.inl e) = (WithLp.fst P).ofLp 0 := by
  have hlo : (localPotential U ν hν g P).1 (e.1.castSucc, e.2) = 0 :=
    (localPotential U ν hν g P).2 _ (Or.inr (Or.inr he))
  have hhi : (localPotential U ν hν g P).1 (e.1.succ, e.2) = 0 :=
    (localPotential U ν hν g P).2 _ (Or.inr (Or.inr he))
  calc
    localGradient U ν hν g P (Sum.inl e) =
        (datumConstant U (WithLp.fst P) +
          Rect.dirichletGradient U (localPotential U ν hν g P)) (Sum.inl e) :=
      congrFun (gradient_localPotential U ν hν g P) _
    _ = (WithLp.fst P).ofLp 0 +
        ((localPotential U ν hν g P).1 (e.1.succ, e.2) -
          (localPotential U ν hν g P).1 (e.1.castSucc, e.2)) := rfl
    _ = _ := by rw [hlo, hhi]; ring

/-- On vertical cell boundaries the minimizing potential component is the
constant vertical datum. -/
theorem localGradient_vertical_boundary (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) (e : Rect.VEdge U)
    (he : e.1.val = 0 ∨ e.1.val = U.m) :
    localGradient U ν hν g P (Sum.inr e) = (WithLp.fst P).ofLp 1 := by
  have bd (x : Rect.Vertex U) (hx : x.1 = e.1) : Rect.onBoundary U x := by
    rcases he with h | h
    · exact Or.inl (by simpa [hx] using h)
    · exact Or.inr (Or.inl (by simpa [hx] using h))
  have hlo : (localPotential U ν hν g P).1 (e.1, e.2.castSucc) = 0 :=
    (localPotential U ν hν g P).2 _ (bd _ rfl)
  have hhi : (localPotential U ν hν g P).1 (e.1, e.2.succ) = 0 :=
    (localPotential U ν hν g P).2 _ (bd _ rfl)
  calc
    localGradient U ν hν g P (Sum.inr e) =
        (datumConstant U (WithLp.fst P) +
          Rect.dirichletGradient U (localPotential U ν hν g P)) (Sum.inr e) :=
      congrFun (gradient_localPotential U ν hν g P) _
    _ = (WithLp.fst P).ofLp 1 +
        ((localPotential U ν hν g P).1 (e.1, e.2.succ) -
          (localPotential U ν hν g P).1 (e.1, e.2.castSucc)) := rfl
    _ = _ := by rw [hlo, hhi]; ring

/-- Kronecker field used to read off a Riesz-represented edge coordinate. -/
def edgeIndicator (U : Rect) (e : Rect.Edge U) : Rect.EdgeField U :=
  fun e' => if e' = e then 1 else 0

lemma inner_edgeIndicator (U : Rect) (e : Rect.Edge U) (F : Rect.EdgeField U) :
    inner ℝ (edgeIndicator U e) F =
      (Rect.area U)⁻¹ * Rect.edgeWeight U e * F e := by
  rw [Rect.inner_eq_edgeInner]
  simp [Rect.edgeInner, edgeIndicator, mul_assoc]

/-- Finite-sum reindexing for a horizontal edge as the lower edge of a face. -/
lemma sum_horizontal_lower {m n : ℕ} (i : Fin m) (j : Fin (n + 1))
    (q : Fin m × Fin n → ℝ) :
    (∑ x : Fin m × Fin n,
      if (x.1, x.2.castSucc) = (i, j) then q x else 0) =
      if h : j.val < n then q (i, ⟨j.val, h⟩) else 0 := by
  classical
  split_ifs with hj
  · let a : Fin m × Fin n := (i, ⟨j.val, hj⟩)
    rw [Fintype.sum_eq_single a]
    · have ha : (a.1, a.2.castSucc) = (i, j) := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          rfl
      rw [if_pos ha]
    · intro b hba
      have hne : (b.1, b.2.castSucc) ≠ (i, j) := by
        intro heq
        apply hba
        apply Prod.ext
        · simpa [a] using congrArg (fun z : Fin m × Fin (n + 1) => z.1) heq
        · apply Fin.ext
          simpa [a] using congrArg (fun z : Fin m × Fin (n + 1) => z.2.val) heq
      simp [hne]
  · apply Finset.sum_eq_zero
    intro x _
    have hne : (x.1, x.2.castSucc) ≠ (i, j) := by
      intro heq
      have hv := congrArg (fun z => z.2.val) heq
      simp only [Fin.val_castSucc] at hv
      omega
    simp [hne]

/-- Finite-sum reindexing for a horizontal edge as the upper edge of a face. -/
lemma sum_horizontal_upper {m n : ℕ} (i : Fin m) (j : Fin (n + 1))
    (q : Fin m × Fin n → ℝ) :
    (∑ x : Fin m × Fin n,
      if (x.1, x.2.succ) = (i, j) then q x else 0) =
      if h : 0 < j.val then q (i, ⟨j.val - 1, by omega⟩) else 0 := by
  classical
  split_ifs with hj
  · let a : Fin m × Fin n := (i, ⟨j.val - 1, by omega⟩)
    rw [Fintype.sum_eq_single a]
    · have ha : (a.1, a.2.succ) = (i, j) := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          simp [a]
          omega
      rw [if_pos ha]
    · intro b hba
      have hne : (b.1, b.2.succ) ≠ (i, j) := by
        intro heq
        apply hba
        apply Prod.ext
        · simpa [a] using congrArg (fun z : Fin m × Fin (n + 1) => z.1) heq
        · apply Fin.ext
          have hv := congrArg (fun z : Fin m × Fin (n + 1) => z.2.val) heq
          simp only [Fin.val_succ] at hv
          simp only [a]
          omega
      simp [hne]
  · apply Finset.sum_eq_zero
    intro x _
    have hne : (x.1, x.2.succ) ≠ (i, j) := by
      intro heq
      have hv := congrArg (fun z => z.2.val) heq
      simp only [Fin.val_succ] at hv
      omega
    simp [hne]

/-- Finite-sum reindexing for a vertical edge as the left edge of a face. -/
lemma sum_vertical_left {m n : ℕ} (i : Fin (m + 1)) (j : Fin n)
    (q : Fin m × Fin n → ℝ) :
    (∑ x : Fin m × Fin n,
      if (x.1.castSucc, x.2) = (i, j) then q x else 0) =
      if h : i.val < m then q (⟨i.val, h⟩, j) else 0 := by
  classical
  split_ifs with hi
  · let a : Fin m × Fin n := (⟨i.val, hi⟩, j)
    rw [Fintype.sum_eq_single a]
    · have ha : (a.1.castSucc, a.2) = (i, j) := by
        apply Prod.ext
        · apply Fin.ext
          rfl
        · rfl
      rw [if_pos ha]
    · intro b hba
      have hne : (b.1.castSucc, b.2) ≠ (i, j) := by
        intro heq
        apply hba
        apply Prod.ext
        · apply Fin.ext
          simpa [a] using congrArg (fun z : Fin (m + 1) × Fin n => z.1.val) heq
        · simpa [a] using congrArg (fun z : Fin (m + 1) × Fin n => z.2) heq
      simp [hne]
  · apply Finset.sum_eq_zero
    intro x _
    have hne : (x.1.castSucc, x.2) ≠ (i, j) := by
      intro heq
      have hv := congrArg (fun z => z.1.val) heq
      simp only [Fin.val_castSucc] at hv
      omega
    simp [hne]

/-- Finite-sum reindexing for a vertical edge as the right edge of a face. -/
lemma sum_vertical_right {m n : ℕ} (i : Fin (m + 1)) (j : Fin n)
    (q : Fin m × Fin n → ℝ) :
    (∑ x : Fin m × Fin n,
      if (x.1.succ, x.2) = (i, j) then q x else 0) =
      if h : 0 < i.val then q (⟨i.val - 1, by omega⟩, j) else 0 := by
  classical
  split_ifs with hi
  · let a : Fin m × Fin n := (⟨i.val - 1, by omega⟩, j)
    rw [Fintype.sum_eq_single a]
    · have ha : (a.1.succ, a.2) = (i, j) := by
        apply Prod.ext
        · apply Fin.ext
          simp [a]
          omega
        · rfl
      rw [if_pos ha]
    · intro b hba
      have hne : (b.1.succ, b.2) ≠ (i, j) := by
        intro heq
        apply hba
        apply Prod.ext
        · apply Fin.ext
          have hv := congrArg (fun z : Fin (m + 1) × Fin n => z.1.val) heq
          simp only [Fin.val_succ] at hv
          simp only [a]
          omega
        · simpa [a] using congrArg (fun z : Fin (m + 1) × Fin n => z.2) heq
      simp [hne]
  · apply Finset.sum_eq_zero
    intro x _
    have hne : (x.1.succ, x.2) ≠ (i, j) := by
      intro heq
      have hv := congrArg (fun z => z.1.val) heq
      simp only [Fin.val_succ] at hv
      omega
    simp [hne]

/-- Signed sum of the one or two plaquettes incident to a horizontal edge. -/
def horizontalIncident (U : Rect) (h : Rect.Face U → ℝ) (F : Rect.EdgeField U)
    (e : Rect.HEdge U) : ℝ :=
  (if he : e.2.val < U.n then
      h (e.1, ⟨e.2.val, he⟩) * Rect.faceB U F (e.1, ⟨e.2.val, he⟩) else 0) +
  (if he : 0 < e.2.val then
      h (e.1, ⟨e.2.val - 1, by omega⟩) *
        Rect.faceB U F (e.1, ⟨e.2.val - 1, by omega⟩) else 0)

/-- Sum of the one or two plaquettes incident to a vertical edge. -/
def verticalIncident (U : Rect) (h : Rect.Face U → ℝ) (F : Rect.EdgeField U)
    (e : Rect.VEdge U) : ℝ :=
  (if he : 0 < e.1.val then
      h (⟨e.1.val - 1, by omega⟩, e.2) *
        Rect.faceA U F (⟨e.1.val - 1, by omega⟩, e.2) else 0) +
  (if he : e.1.val < U.m then
      h (⟨e.1.val, he⟩, e.2) * Rect.faceA U F (⟨e.1.val, he⟩, e.2) else 0)

lemma streamForm_indicator_horizontal (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.HEdge U) :
    Rect.streamForm U h (edgeIndicator U (Sum.inl e)) F =
      -(Rect.area U)⁻¹ * horizontalIncident U h F e := by
  classical
  simp only [Rect.streamForm]
  have hpoint (x : Rect.Face U) : h x *
      (Rect.faceA U (edgeIndicator U (Sum.inl e)) x * Rect.faceB U F x -
        Rect.faceB U (edgeIndicator U (Sum.inl e)) x * Rect.faceA U F x) =
      (if (x.1, x.2.castSucc) = e then h x * Rect.faceB U F x / 2 else 0) +
      (if (x.1, x.2.succ) = e then h x * Rect.faceB U F x / 2 else 0) := by
    simp only [Rect.faceA, Rect.faceB, edgeIndicator, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte]
    split_ifs <;> ring
  rw [Fintype.sum_congr _ _ hpoint]
  rw [Finset.sum_add_distrib, sum_horizontal_lower, sum_horizontal_upper]
  simp only [horizontalIncident]
  split_ifs <;> ring

lemma streamForm_indicator_vertical (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.VEdge U) :
    Rect.streamForm U h (edgeIndicator U (Sum.inr e)) F =
      (Rect.area U)⁻¹ * verticalIncident U h F e := by
  classical
  simp only [Rect.streamForm]
  have hpoint (x : Rect.Face U) : h x *
      (Rect.faceA U (edgeIndicator U (Sum.inr e)) x * Rect.faceB U F x -
        Rect.faceB U (edgeIndicator U (Sum.inr e)) x * Rect.faceA U F x) =
      -((if (x.1.castSucc, x.2) = e then h x * Rect.faceA U F x / 2 else 0) +
        (if (x.1.succ, x.2) = e then h x * Rect.faceA U F x / 2 else 0)) := by
    simp only [Rect.faceA, Rect.faceB, edgeIndicator, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte]
    split_ifs <;> ring
  rw [Fintype.sum_congr _ _ hpoint]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_vertical_left,
    sum_vertical_right]
  simp only [verticalIncident]
  split_ifs <;> ring

/-- Exact horizontal coordinate of the literal weighted-cell stream operator.
The inverse transverse weight is the boundary factor, not an extra hypothesis. -/
theorem streamOperator_horizontal_apply (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.HEdge U) :
    Rect.streamOperator U h F (Sum.inl e) =
      -(Rect.coordWeight U.n e.2)⁻¹ * horizontalIncident U h F e := by
  have hi := Rect.streamOperator_inner U h (edgeIndicator U (Sum.inl e)) F
  rw [inner_edgeIndicator, streamForm_indicator_horizontal] at hi
  simp only [Rect.edgeWeight] at hi
  have hS : Rect.coordWeight U.n e.2 * Rect.streamOperator U h F (Sum.inl e) =
      -horizontalIncident U h F e := by
    apply mul_left_cancel₀ (inv_ne_zero (Rect.area_ne_zero U))
    calc
      (Rect.area U)⁻¹ * (Rect.coordWeight U.n e.2 *
          Rect.streamOperator U h F (Sum.inl e)) =
        (Rect.area U)⁻¹ * Rect.coordWeight U.n e.2 *
          Rect.streamOperator U h F (Sum.inl e) := by ring
      _ = -(Rect.area U)⁻¹ * horizontalIncident U h F e := hi
      _ = (Rect.area U)⁻¹ * (-horizontalIncident U h F e) := by ring
  calc
    Rect.streamOperator U h F (Sum.inl e) =
        (Rect.coordWeight U.n e.2)⁻¹ *
          (Rect.coordWeight U.n e.2 * Rect.streamOperator U h F (Sum.inl e)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Rect.coordWeight_ne_zero e.2), one_mul]
    _ = (Rect.coordWeight U.n e.2)⁻¹ * (-horizontalIncident U h F e) := by rw [hS]
    _ = _ := by ring

/-- Exact vertical coordinate, with the opposite sign fixed by `(celk)`. -/
theorem streamOperator_vertical_apply (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.VEdge U) :
    Rect.streamOperator U h F (Sum.inr e) =
      (Rect.coordWeight U.m e.1)⁻¹ * verticalIncident U h F e := by
  have hi := Rect.streamOperator_inner U h (edgeIndicator U (Sum.inr e)) F
  rw [inner_edgeIndicator, streamForm_indicator_vertical] at hi
  simp only [Rect.edgeWeight] at hi
  have hS : Rect.coordWeight U.m e.1 * Rect.streamOperator U h F (Sum.inr e) =
      verticalIncident U h F e := by
    apply mul_left_cancel₀ (inv_ne_zero (Rect.area_ne_zero U))
    calc
      (Rect.area U)⁻¹ * (Rect.coordWeight U.m e.1 *
          Rect.streamOperator U h F (Sum.inr e)) =
        (Rect.area U)⁻¹ * Rect.coordWeight U.m e.1 *
          Rect.streamOperator U h F (Sum.inr e) := by ring
      _ = (Rect.area U)⁻¹ * verticalIncident U h F e := hi
  calc
    Rect.streamOperator U h F (Sum.inr e) =
        (Rect.coordWeight U.m e.1)⁻¹ *
          (Rect.coordWeight U.m e.1 * Rect.streamOperator U h F (Sum.inr e)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Rect.coordWeight_ne_zero e.1), one_mul]
    _ = _ := by rw [hS]

/-- Boundary specialization: only the incident lower face survives, and the
half transverse weight produces exactly the factor two. -/
theorem streamOperator_horizontal_bottom (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.HEdge U) (he : e.2.val = 0) :
    Rect.streamOperator U h F (Sum.inl e) =
      -2 * h (e.1, ⟨0, U.hn⟩) * Rect.faceB U F (e.1, ⟨0, U.hn⟩) := by
  rw [streamOperator_horizontal_apply]
  simp [horizontalIncident, Rect.coordWeight, he, U.hn]
  ring

/-- Upper boundary specialization, with the preceding face index explicit. -/
theorem streamOperator_horizontal_top (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.HEdge U) (he : e.2.val = U.n) :
    Rect.streamOperator U h F (Sum.inl e) =
      -2 * h (e.1, ⟨U.n - 1, Nat.sub_lt U.hn Nat.zero_lt_one⟩) *
        Rect.faceB U F (e.1, ⟨U.n - 1, Nat.sub_lt U.hn Nat.zero_lt_one⟩) := by
  rw [streamOperator_horizontal_apply]
  simp [horizontalIncident, Rect.coordWeight, he, U.hn]
  ring

/-- At an interior horizontal edge the weight is one and both incident cells
contribute, with the negative sign forced by `(celk)`. -/
theorem streamOperator_horizontal_interior (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.HEdge U)
    (he0 : e.2.val ≠ 0) (heN : e.2.val ≠ U.n) :
    Rect.streamOperator U h F (Sum.inl e) =
      -(h (e.1, ⟨e.2.val, by omega⟩) *
          Rect.faceB U F (e.1, ⟨e.2.val, by omega⟩) +
        h (e.1, ⟨e.2.val - 1, by omega⟩) *
          Rect.faceB U F (e.1, ⟨e.2.val - 1, by omega⟩)) := by
  rw [streamOperator_horizontal_apply]
  have h0 : 0 < e.2.val := Nat.pos_of_ne_zero he0
  have hN : e.2.val < U.n := by omega
  simp [horizontalIncident, Rect.coordWeight, he0, heN, h0, hN]

/-- Left vertical boundary: the incident face enters with positive sign. -/
theorem streamOperator_vertical_left_boundary (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.VEdge U) (he : e.1.val = 0) :
    Rect.streamOperator U h F (Sum.inr e) =
      2 * h (⟨0, U.hm⟩, e.2) * Rect.faceA U F (⟨0, U.hm⟩, e.2) := by
  rw [streamOperator_vertical_apply]
  simp [verticalIncident, Rect.coordWeight, he, U.hm]
  ring

/-- Right vertical boundary, with the preceding face index explicit. -/
theorem streamOperator_vertical_right_boundary (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.VEdge U) (he : e.1.val = U.m) :
    Rect.streamOperator U h F (Sum.inr e) =
      2 * h (⟨U.m - 1, Nat.sub_lt U.hm Nat.zero_lt_one⟩, e.2) *
        Rect.faceA U F (⟨U.m - 1, Nat.sub_lt U.hm Nat.zero_lt_one⟩, e.2) := by
  rw [streamOperator_vertical_apply]
  simp [verticalIncident, Rect.coordWeight, he, U.hm]
  ring

/-- Interior vertical coordinates add both incident-face contributions. -/
theorem streamOperator_vertical_interior (U : Rect) (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) (e : Rect.VEdge U)
    (he0 : e.1.val ≠ 0) (heM : e.1.val ≠ U.m) :
    Rect.streamOperator U h F (Sum.inr e) =
      h (⟨e.1.val - 1, by omega⟩, e.2) *
          Rect.faceA U F (⟨e.1.val - 1, by omega⟩, e.2) +
        h (⟨e.1.val, by omega⟩, e.2) *
          Rect.faceA U F (⟨e.1.val, by omega⟩, e.2) := by
  rw [streamOperator_vertical_apply]
  have h0 : 0 < e.1.val := Nat.pos_of_ne_zero he0
  have hM : e.1.val < U.m := by omega
  simp [verticalIncident, Rect.coordWeight, he0, heM, h0, hM]

/-- A cell-indexed edge field, used for all four quantities in the residual
identity.  The first point selects the cell; the edge is in that cell's local
coordinates. -/
abbrev CellIndexedField (U : Rect) := GridOffset U → Lattice → Rect.EdgeField U

/-- Generic positive horizontal gluing; instantiation with `localFlux` is
literally `tiledHorizontalFluxData`. -/
def gluedCellHorizontalData (U : Rect) (S : CellIndexedField U)
    (θ : GridOffset U) (x : Lattice) : ℝ :=
  Rect.coordWeight U.n (gridHEdge U θ x).2 * S θ x (Sum.inl (gridHEdge U θ x)) +
    if localCoordinate θ.2 x.2 = 0 then
      Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
        S θ (x - step 1) (Sum.inl (cellTopHEdge U θ x))
    else 0

/-- Generic positive vertical gluing, with the same weights as
`tiledVerticalFluxData`. -/
def gluedCellVerticalData (U : Rect) (S : CellIndexedField U)
    (θ : GridOffset U) (x : Lattice) : ℝ :=
  Rect.coordWeight U.m (gridVEdge U θ x).1 * S θ x (Sum.inr (gridVEdge U θ x)) +
    if localCoordinate θ.1 x.1 = 0 then
      Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
        S θ (x - step 0) (Sum.inr (cellRightVEdge U θ x))
    else 0

/-- Generic two-axis glued field. -/
def gluedCellData (U : Rect) (S : CellIndexedField U) (i : Axis)
    (θ : GridOffset U) (x : Lattice) : ℝ :=
  match i with
  | 0 => gluedCellHorizontalData U S θ x
  | 1 => gluedCellVerticalData U S θ x


/-- Scalar subtraction commutes with horizontal edge gluing. -/
lemma gluedCellHorizontalData_sub (U : Rect) (S T : CellIndexedField U)
    (θ : GridOffset U) (x : Lattice) :
    gluedCellHorizontalData U (fun θ x => S θ x - T θ x) θ x =
      gluedCellHorizontalData U S θ x - gluedCellHorizontalData U T θ x := by
  classical
  unfold gluedCellHorizontalData
  change Rect.coordWeight U.n (gridHEdge U θ x).2 *
      (S θ x (Sum.inl (gridHEdge U θ x)) - T θ x (Sum.inl (gridHEdge U θ x))) +
      (if localCoordinate θ.2 x.2 = 0 then
        Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
          (S θ (x - step 1) (Sum.inl (cellTopHEdge U θ x)) -
            T θ (x - step 1) (Sum.inl (cellTopHEdge U θ x))) else 0) = _
  split_ifs <;> ring

/-- Scalar subtraction commutes with vertical edge gluing. -/
lemma gluedCellVerticalData_sub (U : Rect) (S T : CellIndexedField U)
    (θ : GridOffset U) (x : Lattice) :
    gluedCellVerticalData U (fun θ x => S θ x - T θ x) θ x =
      gluedCellVerticalData U S θ x - gluedCellVerticalData U T θ x := by
  classical
  unfold gluedCellVerticalData
  change Rect.coordWeight U.m (gridVEdge U θ x).1 *
      (S θ x (Sum.inr (gridVEdge U θ x)) - T θ x (Sum.inr (gridVEdge U θ x))) +
      (if localCoordinate θ.1 x.1 = 0 then
        Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
          (S θ (x - step 0) (Sum.inr (cellRightVEdge U θ x)) -
            T θ (x - step 0) (Sum.inr (cellRightVEdge U θ x))) else 0) = _
  split_ifs <;> ring

/-- Actual minimizing gradient in the cell containing a point. -/
def cellGradientData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) : CellIndexedField U := fun θ x =>
  localGradient U ν hν (cellFaceData U θ x H) P

/-- Actual minimizing flux in the cell containing a point. -/
def cellFluxData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) : CellIndexedField U := fun θ x =>
  localFlux U ν hν (cellFaceData U θ x H) P

/-- Actual minimizing residual in the cell containing a point. -/
def cellResidualData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) : CellIndexedField U := fun θ x =>
  localResidual U ν hν (cellFaceData U θ x H) P

/-- Literal local stream operator applied to the minimizing gradient. -/
def cellStreamGradientData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) : CellIndexedField U := fun θ x =>
  Rect.streamOperator U (cellFaceData U θ x H) (cellGradientData U ν hν P H θ x)

/-- Glued potential component, with no corrector-flux substitution. -/
def tiledGradientData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) : ℝ :=
  gluedCellData U (cellGradientData U ν hν P H) i θ x

/-- Glued local stream coordinates.  The remaining geometric compatibility is
that this is the literal global stream operator on `tiledGradientData`. -/
def tiledLocalStreamData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) : ℝ :=
  gluedCellData U (cellStreamGradientData U ν hν P H) i θ x

/-- Boundary-half-weighted average of `F_Q - R_Q`. -/
def tiledGradientSubResidualData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) : ℝ :=
  gluedCellData U (fun θ x => cellGradientData U ν hν P H θ x -
    cellResidualData U ν hν P H θ x) i θ x

/-- The already-existing physical flux is generic gluing of the actual local
flux, definitionally. -/
theorem tiledFluxData_eq_gluedCellData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledFluxData U ν hν P i H θ x =
      gluedCellData U (cellFluxData U ν hν P H) i θ x := rfl

/-- Horizontal residual gluing, before identifying the glued local stream with
`K_g`.  Every term and coefficient comes from the actual minimizing fields. -/
theorem tiledHorizontal_residual_algebra (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    ν * gluedCellHorizontalData U (cellGradientData U ν hν P H) θ x +
        gluedCellHorizontalData U (cellStreamGradientData U ν hν P H) θ x -
        tiledHorizontalFluxData U ν hν P H θ x =
      ν * gluedCellHorizontalData U (fun θ x =>
        cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x) θ x := by
  let g0 := cellFaceData U θ x H
  let g1 := cellFaceData U θ (x - step 1) H
  have h0 := congrFun (local_residual_identity U ν hν g0 P)
    (Sum.inl (gridHEdge U θ x))
  have h1 := congrFun (local_residual_identity U ν hν g1 P)
    (Sum.inl (cellTopHEdge U θ x))
  change ν * localGradient U ν hν g0 P (Sum.inl (gridHEdge U θ x)) +
      Rect.streamOperator U g0 (localGradient U ν hν g0 P) (Sum.inl (gridHEdge U θ x)) -
      localFlux U ν hν g0 P (Sum.inl (gridHEdge U θ x)) =
    ν * (localGradient U ν hν g0 P (Sum.inl (gridHEdge U θ x)) -
      localResidual U ν hν g0 P (Sum.inl (gridHEdge U θ x))) at h0
  change ν * localGradient U ν hν g1 P (Sum.inl (cellTopHEdge U θ x)) +
      Rect.streamOperator U g1 (localGradient U ν hν g1 P) (Sum.inl (cellTopHEdge U θ x)) -
      localFlux U ν hν g1 P (Sum.inl (cellTopHEdge U θ x)) =
    ν * (localGradient U ν hν g1 P (Sum.inl (cellTopHEdge U θ x)) -
      localResidual U ν hν g1 P (Sum.inl (cellTopHEdge U θ x))) at h1
  rw [gluedCellHorizontalData_sub]
  unfold gluedCellHorizontalData tiledHorizontalFluxData cellGradientData
    cellStreamGradientData cellResidualData
  change _ + _ - (Rect.coordWeight U.n (gridHEdge U θ x).2 *
      localFlux U ν hν g0 P _ + _) = _
  simp only [g0, g1, cellGradientData] at h0 h1 ⊢
  by_cases hb : localCoordinate θ.2 x.2 = 0
  · simp only [hb, ↓reduceIte]
    linear_combination Rect.coordWeight U.n (gridHEdge U θ x).2 * h0 +
      Rect.coordWeight U.n (cellTopHEdge U θ x).2 * h1
  · simp only [hb, ↓reduceIte, add_zero]
    linear_combination Rect.coordWeight U.n (gridHEdge U θ x).2 * h0

/-- Vertical residual gluing, with the opposite stream-coordinate sign already
inside `Rect.streamOperator`. -/
theorem tiledVertical_residual_algebra (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    ν * gluedCellVerticalData U (cellGradientData U ν hν P H) θ x +
        gluedCellVerticalData U (cellStreamGradientData U ν hν P H) θ x -
        tiledVerticalFluxData U ν hν P H θ x =
      ν * gluedCellVerticalData U (fun θ x =>
        cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x) θ x := by
  let g0 := cellFaceData U θ x H
  let g1 := cellFaceData U θ (x - step 0) H
  have h0 := congrFun (local_residual_identity U ν hν g0 P)
    (Sum.inr (gridVEdge U θ x))
  have h1 := congrFun (local_residual_identity U ν hν g1 P)
    (Sum.inr (cellRightVEdge U θ x))
  change ν * localGradient U ν hν g0 P (Sum.inr (gridVEdge U θ x)) +
      Rect.streamOperator U g0 (localGradient U ν hν g0 P) (Sum.inr (gridVEdge U θ x)) -
      localFlux U ν hν g0 P (Sum.inr (gridVEdge U θ x)) =
    ν * (localGradient U ν hν g0 P (Sum.inr (gridVEdge U θ x)) -
      localResidual U ν hν g0 P (Sum.inr (gridVEdge U θ x))) at h0
  change ν * localGradient U ν hν g1 P (Sum.inr (cellRightVEdge U θ x)) +
      Rect.streamOperator U g1 (localGradient U ν hν g1 P) (Sum.inr (cellRightVEdge U θ x)) -
      localFlux U ν hν g1 P (Sum.inr (cellRightVEdge U θ x)) =
    ν * (localGradient U ν hν g1 P (Sum.inr (cellRightVEdge U θ x)) -
      localResidual U ν hν g1 P (Sum.inr (cellRightVEdge U θ x))) at h1
  rw [gluedCellVerticalData_sub]
  unfold gluedCellVerticalData tiledVerticalFluxData cellGradientData
    cellStreamGradientData cellResidualData
  change _ + _ - (Rect.coordWeight U.m (gridVEdge U θ x).1 *
      localFlux U ν hν g0 P _ + _) = _
  simp only [g0, g1, cellGradientData] at h0 h1 ⊢
  by_cases hb : localCoordinate θ.1 x.1 = 0
  · simp only [hb, ↓reduceIte]
    linear_combination Rect.coordWeight U.m (gridVEdge U θ x).1 * h0 +
      Rect.coordWeight U.m (cellRightVEdge U θ x).1 * h1
  · simp only [hb, ↓reduceIte, add_zero]
    linear_combination Rect.coordWeight U.m (gridVEdge U θ x).1 * h0

/-- Combined residual gluing for all bonds on the rectangular tiling. -/
theorem tiled_residual_algebra (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    ν * tiledGradientData U ν hν P H i θ x +
        tiledLocalStreamData U ν hν P H i θ x - tiledFluxData U ν hν P i H θ x =
      ν * tiledGradientSubResidualData U ν hν P H i θ x := by
  fin_cases i
  · exact tiledHorizontal_residual_algebra U ν hν P H θ x
  · exact tiledVertical_residual_algebra U ν hν P H θ x

/-- Horizontal four-edge average on the full lattice. -/
def fullFaceA (F : Axis → Lattice → ℝ) (x : Lattice) : ℝ :=
  (F 0 x + F 0 (x + step 1)) / 2

/-- Vertical four-edge average on the full lattice. -/
def fullFaceB (F : Axis → Lattice → ℝ) (x : Lattice) : ℝ :=
  (F 1 x + F 1 (x + step 0)) / 2

/-- Literal full-plane Riesz coordinate of the face form
`-2 ∑ h (A F B H - B F A H)`.  Horizontal values use the two incident
vertical averages; vertical values use the two horizontal averages. -/
def fullStreamData (H : Lattice → ℝ) (F : Axis → Lattice → ℝ)
    (i : Axis) (x : Lattice) : ℝ :=
  match i with
  | 0 => -(H x * fullFaceB F x + H (x - step 1) * fullFaceB F (x - step 1))
  | 1 => H (x - step 0) * fullFaceA F (x - step 0) + H x * fullFaceA F x

/-- The one remaining geometric edge defect.  It compares the literal global
stream operator on the glued minimizing field with the boundary-glued local
stream coordinates; it is not assumed to vanish. -/
def fullStreamResidualDefect (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) : ℝ :=
  fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x -
    tiledLocalStreamData U ν hν P H i θ x

/-- Full-plane residual formula with the exact unresolved edge defect.  This is
an unconditional identity for the actual cell minimizers, not a conditional
interface asserting `fullStreamResidualDefect = 0`. -/
theorem tiled_fullStream_residual_with_defect (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    ν * tiledGradientData U ν hν P H i θ x +
        fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x -
        tiledFluxData U ν hν P i H θ x =
      ν * tiledGradientSubResidualData U ν hν P H i θ x +
        fullStreamResidualDefect U ν hν P H i θ x := by
  have h := tiled_residual_algebra U ν hν P H i θ x
  unfold fullStreamResidualDefect
  linear_combination h

/-- Paper normalization `z = ν⁻¹((νI+K_g)F-J)`, with the defect scaled by
exactly the same `ν⁻¹`; no `L²` or divergence claim is included. -/
theorem tiled_residual_z_with_defect (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    ν⁻¹ * (ν * tiledGradientData U ν hν P H i θ x +
        fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x -
        tiledFluxData U ν hν P i H θ x) =
      tiledGradientSubResidualData U ν hν P H i θ x +
        ν⁻¹ * fullStreamResidualDefect U ν hν P H i θ x := by
  rw [tiled_fullStream_residual_with_defect]
  have hν0 : ν ≠ 0 := hν.ne'
  field_simp [hν0]

/-- Exactly one face (per cell) survives in the glued horizontal stream at a
perpendicular seam.  The two factors `1/2` cancel the local boundary `2`s. -/
theorem gluedCellHorizontalData_stream_of_boundary (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hb : localCoordinate θ.2 x.2 = 0) :
    gluedCellHorizontalData U (cellStreamGradientData U ν hν P H) θ x =
      -(cellFaceData U θ x H ((gridHEdge U θ x).1, ⟨0, U.hn⟩) *
          Rect.faceB U (cellGradientData U ν hν P H θ x)
            ((gridHEdge U θ x).1, ⟨0, U.hn⟩) +
        cellFaceData U θ (x - step 1) H
            ((gridHEdge U θ x).1, ⟨U.n - 1, Nat.sub_lt U.hn Nat.zero_lt_one⟩) *
          Rect.faceB U (cellGradientData U ν hν P H θ (x - step 1))
            ((gridHEdge U θ x).1, ⟨U.n - 1, Nat.sub_lt U.hn Nat.zero_lt_one⟩)) := by
  let e := gridHEdge U θ x
  let t := cellTopHEdge U θ x
  have he : e.2.val = 0 := hb
  have ht : t.2.val = U.n := rfl
  have hte : t.1 = e.1 := rfl
  have hw0 : Rect.coordWeight U.n e.2 = 1 / 2 := by
    simp [Rect.coordWeight, e, gridHEdge, localVertexCoordinate, hb]
  have hw1 : Rect.coordWeight U.n t.2 = 1 / 2 := by
    simp [Rect.coordWeight, t, cellTopHEdge]
  unfold gluedCellHorizontalData cellStreamGradientData
  change Rect.coordWeight U.n e.2 *
      Rect.streamOperator U (cellFaceData U θ x H)
        (cellGradientData U ν hν P H θ x) (Sum.inl e) +
      (if localCoordinate θ.2 x.2 = 0 then
        Rect.coordWeight U.n t.2 *
          Rect.streamOperator U (cellFaceData U θ (x - step 1) H)
            (cellGradientData U ν hν P H θ (x - step 1)) (Sum.inl t) else 0) = _
  rw [if_pos hb, hw0, hw1, streamOperator_horizontal_bottom U _ _ e he,
    streamOperator_horizontal_top U _ _ t ht, hte]
  ring

/-- Vertical seam specialization; signs are positive, exactly as in the local
vertical Riesz coordinate. -/
theorem gluedCellVerticalData_stream_of_boundary (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hb : localCoordinate θ.1 x.1 = 0) :
    gluedCellVerticalData U (cellStreamGradientData U ν hν P H) θ x =
      cellFaceData U θ (x - step 0) H
          (⟨U.m - 1, Nat.sub_lt U.hm Nat.zero_lt_one⟩, (gridVEdge U θ x).2) *
        Rect.faceA U (cellGradientData U ν hν P H θ (x - step 0))
          (⟨U.m - 1, Nat.sub_lt U.hm Nat.zero_lt_one⟩, (gridVEdge U θ x).2) +
      cellFaceData U θ x H (⟨0, U.hm⟩, (gridVEdge U θ x).2) *
        Rect.faceA U (cellGradientData U ν hν P H θ x)
          (⟨0, U.hm⟩, (gridVEdge U θ x).2) := by
  let e := gridVEdge U θ x
  let t := cellRightVEdge U θ x
  have he : e.1.val = 0 := hb
  have ht : t.1.val = U.m := rfl
  have hte : t.2 = e.2 := rfl
  have hw0 : Rect.coordWeight U.m e.1 = 1 / 2 := by
    simp [Rect.coordWeight, e, gridVEdge, localVertexCoordinate, hb]
  have hw1 : Rect.coordWeight U.m t.1 = 1 / 2 := by
    simp [Rect.coordWeight, t, cellRightVEdge]
  unfold gluedCellVerticalData cellStreamGradientData
  change Rect.coordWeight U.m e.1 *
      Rect.streamOperator U (cellFaceData U θ x H)
        (cellGradientData U ν hν P H θ x) (Sum.inr e) +
      (if localCoordinate θ.1 x.1 = 0 then
        Rect.coordWeight U.m t.1 *
          Rect.streamOperator U (cellFaceData U θ (x - step 0) H)
            (cellGradientData U ν hν P H θ (x - step 0)) (Sum.inr t) else 0) = _
  rw [if_pos hb, hw0, hw1, streamOperator_vertical_left_boundary U _ _ e he,
    streamOperator_vertical_right_boundary U _ _ t ht, hte]
  change _ = cellFaceData U θ (x - step 0) H
      (⟨U.m - 1, Nat.sub_lt U.hm Nat.zero_lt_one⟩, e.2) * _ + _
  ring

/-- Away from a perpendicular seam, the glued horizontal stream is precisely
the sum of the two faces of the one selected cell. -/
theorem gluedCellHorizontalData_stream_of_nonboundary (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hb : localCoordinate θ.2 x.2 ≠ 0) :
    gluedCellHorizontalData U (cellStreamGradientData U ν hν P H) θ x =
      -(cellFaceData U θ x H
            ((gridHEdge U θ x).1, ⟨localCoordinate θ.2 x.2, localCoordinate_lt θ.2 x.2⟩) *
          Rect.faceB U (cellGradientData U ν hν P H θ x)
            ((gridHEdge U θ x).1, ⟨localCoordinate θ.2 x.2, localCoordinate_lt θ.2 x.2⟩) +
        cellFaceData U θ x H
            ((gridHEdge U θ x).1, ⟨localCoordinate θ.2 x.2 - 1, (Nat.sub_le _ _).trans_lt (localCoordinate_lt θ.2 x.2)⟩) *
          Rect.faceB U (cellGradientData U ν hν P H θ x)
            ((gridHEdge U θ x).1, ⟨localCoordinate θ.2 x.2 - 1, (Nat.sub_le _ _).trans_lt (localCoordinate_lt θ.2 x.2)⟩)) := by
  let e := gridHEdge U θ x
  have he0 : e.2.val ≠ 0 := hb
  have heN : e.2.val ≠ U.n := by
    have hlt := localCoordinate_lt θ.2 x.2
    change localCoordinate θ.2 x.2 ≠ U.n
    omega
  have hN : e.2.val < U.n := by omega
  have hw : Rect.coordWeight U.n e.2 = 1 :=
    coordWeight_localVertex_eq_one θ.2 x.2 hb
  unfold gluedCellHorizontalData cellStreamGradientData
  change Rect.coordWeight U.n e.2 *
      Rect.streamOperator U (cellFaceData U θ x H)
        (cellGradientData U ν hν P H θ x) (Sum.inl e) +
      (if localCoordinate θ.2 x.2 = 0 then _ else 0) = _
  rw [if_neg hb, add_zero, hw, one_mul,
    streamOperator_horizontal_interior U _ _ e he0 heN]
  rfl

/-- Away from a vertical seam, both terms belong to the selected cell. -/
theorem gluedCellVerticalData_stream_of_nonboundary (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hb : localCoordinate θ.1 x.1 ≠ 0) :
    gluedCellVerticalData U (cellStreamGradientData U ν hν P H) θ x =
      cellFaceData U θ x H (⟨localCoordinate θ.1 x.1 - 1, (Nat.sub_le _ _).trans_lt (localCoordinate_lt θ.1 x.1)⟩,
          (gridVEdge U θ x).2) *
        Rect.faceA U (cellGradientData U ν hν P H θ x)
          (⟨localCoordinate θ.1 x.1 - 1, (Nat.sub_le _ _).trans_lt (localCoordinate_lt θ.1 x.1)⟩, (gridVEdge U θ x).2) +
      cellFaceData U θ x H (⟨localCoordinate θ.1 x.1, localCoordinate_lt θ.1 x.1⟩,
          (gridVEdge U θ x).2) *
        Rect.faceA U (cellGradientData U ν hν P H θ x)
          (⟨localCoordinate θ.1 x.1, localCoordinate_lt θ.1 x.1⟩,
            (gridVEdge U θ x).2) := by
  let e := gridVEdge U θ x
  have he0 : e.1.val ≠ 0 := hb
  have heM : e.1.val ≠ U.m := by
    have hlt := localCoordinate_lt θ.1 x.1
    change localCoordinate θ.1 x.1 ≠ U.m
    omega
  have hM : e.1.val < U.m := by omega
  have hw : Rect.coordWeight U.m e.1 = 1 :=
    coordWeight_localVertex_eq_one θ.1 x.1 hb
  unfold gluedCellVerticalData cellStreamGradientData
  change Rect.coordWeight U.m e.1 *
      Rect.streamOperator U (cellFaceData U θ x H)
        (cellGradientData U ν hν P H θ x) (Sum.inr e) +
      (if localCoordinate θ.1 x.1 = 0 then _ else 0) = _
  rw [if_neg hb, add_zero, hw, one_mul,
    streamOperator_vertical_interior U _ _ e he0 heM]
  rfl

/-- The glued minimizing horizontal gradient is the selected cell value, also
on a seam: both incident values are the common horizontal datum. -/
theorem tiledGradientData_horizontal_current (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledGradientData U ν hν P H 0 θ x =
      cellGradientData U ν hν P H θ x (Sum.inl (gridHEdge U θ x)) := by
  let e := gridHEdge U θ x
  let t := cellTopHEdge U θ x
  by_cases hb : localCoordinate θ.2 x.2 = 0
  · have he : e.2.val = 0 := hb
    have ht : t.2.val = U.n := rfl
    have hw0 : Rect.coordWeight U.n e.2 = 1 / 2 := by
      simp [Rect.coordWeight, e, gridHEdge, localVertexCoordinate, hb]
    have hw1 : Rect.coordWeight U.n t.2 = 1 / 2 := by
      simp [Rect.coordWeight, t, cellTopHEdge]
    have h0 := localGradient_horizontal_boundary U ν hν (cellFaceData U θ x H) P e
      (Or.inl he)
    have h1 := localGradient_horizontal_boundary U ν hν
      (cellFaceData U θ (x - step 1) H) P t (Or.inr ht)
    unfold tiledGradientData gluedCellData gluedCellHorizontalData cellGradientData
    change Rect.coordWeight U.n e.2 * _ + (if localCoordinate θ.2 x.2 = 0 then
      Rect.coordWeight U.n t.2 * _ else 0) = _
    rw [if_pos hb, hw0, hw1, h0, h1]
    ring
  · have hw : Rect.coordWeight U.n e.2 = 1 :=
      coordWeight_localVertex_eq_one θ.2 x.2 hb
    unfold tiledGradientData gluedCellData gluedCellHorizontalData cellGradientData
    change Rect.coordWeight U.n e.2 * _ + (if localCoordinate θ.2 x.2 = 0 then _ else 0) = _
    rw [if_neg hb, add_zero, hw, one_mul]

/-- The vertical counterpart, with the common vertical datum on seams. -/
theorem tiledGradientData_vertical_current (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledGradientData U ν hν P H 1 θ x =
      cellGradientData U ν hν P H θ x (Sum.inr (gridVEdge U θ x)) := by
  let e := gridVEdge U θ x
  let t := cellRightVEdge U θ x
  by_cases hb : localCoordinate θ.1 x.1 = 0
  · have he : e.1.val = 0 := hb
    have ht : t.1.val = U.m := rfl
    have hw0 : Rect.coordWeight U.m e.1 = 1 / 2 := by
      simp [Rect.coordWeight, e, gridVEdge, localVertexCoordinate, hb]
    have hw1 : Rect.coordWeight U.m t.1 = 1 / 2 := by
      simp [Rect.coordWeight, t, cellRightVEdge]
    have h0 := localGradient_vertical_boundary U ν hν (cellFaceData U θ x H) P e
      (Or.inl he)
    have h1 := localGradient_vertical_boundary U ν hν
      (cellFaceData U θ (x - step 0) H) P t (Or.inr ht)
    unfold tiledGradientData gluedCellData gluedCellVerticalData cellGradientData
    change Rect.coordWeight U.m e.1 * _ + (if localCoordinate θ.1 x.1 = 0 then
      Rect.coordWeight U.m t.1 * _ else 0) = _
    rw [if_pos hb, hw0, hw1, h0, h1]
    ring
  · have hw : Rect.coordWeight U.m e.1 = 1 :=
      coordWeight_localVertex_eq_one θ.1 x.1 hb
    unfold tiledGradientData gluedCellData gluedCellVerticalData cellGradientData
    change Rect.coordWeight U.m e.1 * _ + (if localCoordinate θ.1 x.1 = 0 then _ else 0) = _
    rw [if_neg hb, add_zero, hw, one_mul]

#print axioms tiledGradientData_horizontal_current
#print axioms tiledGradientData_vertical_current

#print axioms gluedCellHorizontalData_stream_of_nonboundary
#print axioms gluedCellVerticalData_stream_of_nonboundary

#print axioms gluedCellHorizontalData_stream_of_boundary
#print axioms gluedCellVerticalData_stream_of_boundary

#print axioms tiled_fullStream_residual_with_defect
#print axioms tiled_residual_z_with_defect

#print axioms tiledHorizontal_residual_algebra
#print axioms tiledVertical_residual_algebra
#print axioms tiled_residual_algebra

#print axioms streamOperator_horizontal_bottom
#print axioms streamOperator_horizontal_top
#print axioms streamOperator_horizontal_interior
#print axioms streamOperator_vertical_left_boundary
#print axioms streamOperator_vertical_right_boundary
#print axioms streamOperator_vertical_interior

#print axioms sum_horizontal_lower
#print axioms sum_horizontal_upper
#print axioms sum_vertical_left
#print axioms sum_vertical_right
#print axioms local_residual_identity
#print axioms localGradient_horizontal_boundary
#print axioms localGradient_vertical_boundary
#print axioms streamOperator_horizontal_apply
#print axioms streamOperator_vertical_apply

end
end SquareIce.InfiniteVolume.StationaryCellTrial
