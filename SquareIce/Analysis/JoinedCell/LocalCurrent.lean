import SquareIce.Analysis.JoinedCell.Qjoin

set_option warningAsError true

/-!
# Local skew current on an actual rectangular cell

The three nonzero contributions on each plaquette are those in the proof of
Proposition qlocal, equation qcomm, in paper/main.tex. Boundary edge weights
are retained. The local commutator is tested against arbitrary vertex
functions, including functions nonzero on the boundary.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce

noncomputable section

/-- The average of a vertex function at the two endpoints of a positive edge. -/
def cellEdgeAverage (U : Rect) (v : Vertex U → ℝ) (e : Edge U) : ℝ :=
  (v (leftEndpoint U e) + v (rightEndpoint U e)) / 2

/-- Multiplication of an edge field by the edge average of a vertex function. -/
def cellAverageMul (U : Rect) (v : Vertex U → ℝ) (F : EdgeField U) :
    EdgeField U := fun e => cellEdgeAverage U v e * F e

theorem gradient_product_eq_cellAverageMul (U : Rect) (v w : Vertex U → ℝ) :
    gradient U (fun x => v x * w x) =
      cellAverageMul U v (gradient U w) + cellAverageMul U w (gradient U v) := by
  funext e
  simp only [gradient_eq_endpoints, edgeField_add_apply,
    cellAverageMul, cellEdgeAverage]
  ring

private def curBottom (U : Rect) (z : Face U) : Edge U :=
  Sum.inl (z.1,z.2.castSucc)

private def curTop (U : Rect) (z : Face U) : Edge U :=
  Sum.inl (z.1,z.2.succ)

private def curLeft (U : Rect) (z : Face U) : Edge U :=
  Sum.inr (z.1.castSucc,z.2)

private def curRight (U : Rect) (z : Face U) : Edge U :=
  Sum.inr (z.1.succ,z.2)

private def curA0 (U : Rect) (A : EdgeField U) (z : Face U) : ℝ :=
  A (curTop U z) * A (curRight U z) -
    A (curBottom U z) * A (curLeft U z)

private def curA1 (U : Rect) (A : EdgeField U) (z : Face U) : ℝ :=
  A (curTop U z) * A (curLeft U z) -
    A (curBottom U z) * A (curRight U z)

/-- The contribution multiplied by the weight of the receiving edge.
The top edge receives zero, as in the manuscript. -/
def weightedPlaquetteCurrent (U : Rect) (g : Face U → ℝ)
    (A : EdgeField U) (z : Face U) (e : Edge U) : ℝ :=
  (if e = curBottom U z then g z * (curA0 U A z - curA1 U A z) / 4 else 0) -
  (if e = curLeft U z then g z * curA0 U A z / 4 else 0) -
  (if e = curRight U z then g z * curA1 U A z / 4 else 0)

/-- The manuscript's W_g(A), after summing every incident contribution and
dividing by the exact receiving edge weight. -/
def cellSkewCurrent (U : Rect) (g : Face U → ℝ) (A : EdgeField U) :
    EdgeField U := fun e =>
  (edgeWeight U e)⁻¹ * ∑ z : Face U, weightedPlaquetteCurrent U g A z e

private lemma current_edge_selector (U : Rect) (v : Edge U → ℝ)
    (a : Edge U) (c : ℝ) :
    (∑ e : Edge U, v e * (if e = a then c else 0)) = v a * c := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro e _ he
    simp [he]
  · simp

private lemma weightedPlaquetteCurrent_pairing (U : Rect)
    (g : Face U → ℝ) (A : EdgeField U) (η : Vertex U → ℝ) (z : Face U) :
    (∑ e : Edge U, gradient U η e * weightedPlaquetteCurrent U g A z e) =
      -2 * (g z * (faceA U (cellAverageMul U η A) z * faceB U A z -
        faceB U (cellAverageMul U η A) z * faceA U A z)) := by
  classical
  unfold weightedPlaquetteCurrent
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [current_edge_selector U (gradient U η) (curBottom U z),
    current_edge_selector U (gradient U η) (curLeft U z),
    current_edge_selector U (gradient U η) (curRight U z)]
  simp only [curA0, curA1, curBottom, curTop, curLeft, curRight,
    gradient_h, gradient_v, faceA, faceB, cellAverageMul, cellEdgeAverage,
    leftEndpoint, rightEndpoint]
  ring

/-- Exact commutator identity qcomm on every finite rectangular cell. -/
theorem cellSkewCurrent_commutator (U : Rect) (g : Face U → ℝ)
    (A : EdgeField U) (η : Vertex U → ℝ) :
    inner ℝ (cellAverageMul U η A) (streamOperator U g A) =
      inner ℝ (gradient U η) (cellSkewCurrent U g A) := by
  rw [streamOperator_inner, inner_eq_edgeInner]
  unfold streamForm edgeInner
  have hterm (e : Edge U) :
      edgeWeight U e * gradient U η e * cellSkewCurrent U g A e =
        ∑ z : Face U, gradient U η e * weightedPlaquetteCurrent U g A z e := by
    unfold cellSkewCurrent
    calc
      _ = gradient U η e * ∑ z : Face U, weightedPlaquetteCurrent U g A z e := by
        field_simp [(edgeWeight_pos U e).ne']
      _ = _ := Finset.mul_sum _ _ _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [weightedPlaquetteCurrent_pairing]
  rw [← Finset.mul_sum]
  ring

/-- The skew current vanishes for a constant two-vector on the cell,
including boundary contributions. -/
theorem cellSkewCurrent_constant (U : Rect) (g : Face U → ℝ)
    (p : Fin 2 → ℝ) :
    cellSkewCurrent U g (constantField U p) = 0 := by
  funext e
  have h0 (z : Face U) : curA0 U (constantField U p) z = 0 := by
    simp [curA0, curTop, curRight, curBottom, curLeft]
  have h1 (z : Face U) : curA1 U (constantField U p) z = 0 := by
    simp [curA1, curTop, curRight, curBottom, curLeft]
  unfold cellSkewCurrent
  simp [weightedPlaquetteCurrent, h0, h1, edgeField_zero_apply]

theorem cellAverageMul_add (U : Rect) (η : Vertex U → ℝ)
    (A B : EdgeField U) :
    cellAverageMul U η (A + B) =
      cellAverageMul U η A + cellAverageMul U η B := by
  funext e
  simp [cellAverageMul, mul_add]

/-- Polarization of qcomm, with the same current as in the quadratic identity. -/
theorem cellSkewCurrent_polarization (U : Rect) (g : Face U → ℝ)
    (A B : EdgeField U) (η : Vertex U → ℝ) :
    inner ℝ (cellAverageMul U η A) (streamOperator U g B) +
      inner ℝ (cellAverageMul U η B) (streamOperator U g A) =
    inner ℝ (gradient U η)
      (cellSkewCurrent U g (A + B) - cellSkewCurrent U g A -
        cellSkewCurrent U g B) := by
  have h := cellSkewCurrent_commutator U g (A + B) η
  have ha := cellSkewCurrent_commutator U g A η
  have hb := cellSkewCurrent_commutator U g B η
  rw [cellAverageMul_add, map_add] at h
  simp only [inner_sub_right]
  simp only [inner_add_left, inner_add_right] at h
  linarith only [h, ha, hb]


theorem cellAverageMul_sub (U : Rect) (η : Vertex U → ℝ)
    (A B : EdgeField U) :
    cellAverageMul U η (A - B) =
      cellAverageMul U η A - cellAverageMul U η B := by
  funext e
  change cellEdgeAverage U η e * (A e - B e) =
    cellEdgeAverage U η e * A e - cellEdgeAverage U η e * B e
  ring

theorem cellAverageMul_inner_swap (U : Rect) (η : Vertex U → ℝ)
    (A B : EdgeField U) :
    inner ℝ (cellAverageMul U η A) B =
      inner ℝ (cellAverageMul U η B) A := by
  simp only [inner_eq_edgeInner, edgeInner, cellAverageMul]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

private lemma cellAverageMul_inner_move (U : Rect) (η : Vertex U → ℝ)
    (A B : EdgeField U) :
    inner ℝ (cellAverageMul U η A) B =
      inner ℝ A (cellAverageMul U η B) := by
  calc
    _ = inner ℝ (cellAverageMul U η B) A := cellAverageMul_inner_swap U η A B
    _ = _ := real_inner_comm _ _

/-- Literal d-current of qcurr. The two potentials have not been replaced
by an independent choice for each test. -/
def cellEnergyCurrent (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ : Vertex U → ℝ) : EdgeField U :=
  -cellAverageMul U u (F + streamOperator U g R) -
  cellAverageMul U ψ (J - q) -
  cellSkewCurrent U g (F + R) +
  cellSkewCurrent U g F + cellSkewCurrent U g (p + R)

/-- The unscaled g-current: the manuscript divides this field by sbar. -/
def cellResidualCurrent (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ : Vertex U → ℝ) : EdgeField U :=
  cellEnergyCurrent U g p q F J R u ψ +
    (2 : ℝ) • cellAverageMul U u J + (2 : ℝ) • cellSkewCurrent U g F

/-- The first identity of qdens in its exact weighted weak form.
The two product tests are the Euler equation and the orthogonality of
J-q to all gradients; they are instantiated by the actual minimizer below. -/
theorem cellEnergyCurrent_weak (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ η : Vertex U → ℝ)
    (hF : F = p + gradient U u)
    (hR : R = J - streamOperator U g F)
    (hψ : gradient U ψ = R)
    (hp : cellSkewCurrent U g p = 0)
    (hu : inner ℝ (gradient U (fun x => η x * u x))
      (F + streamOperator U g R) = 0)
    (hJ : inner ℝ (gradient U (fun x => η x * ψ x)) (J - q) = 0) :
    inner ℝ (cellAverageMul U η F) F +
      inner ℝ (cellAverageMul U η R) R -
      inner ℝ (cellAverageMul U η p) F -
      inner ℝ (cellAverageMul U η (q - streamOperator U g p)) R =
      inner ℝ (gradient U η) (cellEnergyCurrent U g p q F J R u ψ) := by
  let K := streamOperator U g
  have hgu : gradient U u = F - p := by rw [hF]; abel
  have hK : K (F - p) = K F - K p := map_sub K F p
  have hB : R - (q - K p) = (J - q) - K (F - p) := by
    rw [hK]
    change R - (q - streamOperator U g p) =
      J - q - (streamOperator U g F - streamOperator U g p)
    rw [hR]
    abel
  rw [gradient_product_eq_cellAverageMul, hgu, inner_add_left] at hu
  rw [gradient_product_eq_cellAverageMul, hψ, inner_add_left] at hJ
  rw [cellAverageMul_inner_move U u (gradient U η)] at hu
  rw [cellAverageMul_inner_move U ψ (gradient U η)] at hJ
  have hpol := cellSkewCurrent_polarization U g F R η
  have hpolp := cellSkewCurrent_polarization U g p R η
  have hconst : inner ℝ (gradient U η) (cellSkewCurrent U g p) = 0 := by
    rw [hp, inner_zero_right]
  unfold cellEnergyCurrent
  simp only [inner_add_right, inner_sub_right, inner_neg_right]
  rw [cellAverageMul_inner_swap U η (q - K p) R]
  change inner ℝ (cellAverageMul U η F) F +
      inner ℝ (cellAverageMul U η R) R -
      inner ℝ (cellAverageMul U η p) F -
      inner ℝ (cellAverageMul U η R) (q - K p) = _
  have hd : inner ℝ (cellAverageMul U η R) R -
      inner ℝ (cellAverageMul U η R) (q - K p) =
        inner ℝ (cellAverageMul U η R) (J - q) -
          inner ℝ (cellAverageMul U η R) (K F - K p) := by
    calc
      _ = inner ℝ (cellAverageMul U η R) (R - (q - K p)) := by
        symm
        rw [inner_sub_right]
      _ = _ := by rw [hB, hK, inner_sub_right]
  simp only [cellAverageMul_sub, inner_sub_left, inner_add_right] at hu
  simp only [inner_sub_right] at hd hJ hpol hpolp ⊢
  dsimp only [K] at *
  linarith only [hd, hu, hJ, hpol, hpolp, hconst]


/-- The mixed gradient/residual identity used in the second part of qdens. -/
theorem cellGradientResidual_weak (U : Rect) (g : Face U → ℝ)
    (p F J R : EdgeField U) (u η : Vertex U → ℝ)
    (hF : F = p + gradient U u)
    (hR : R = J - streamOperator U g F)
    (hJ : inner ℝ (gradient U (fun x => η x * u x)) J = 0) :
    inner ℝ (cellAverageMul U η F) R =
      inner ℝ (cellAverageMul U η p) J +
        inner ℝ (gradient U η) (-cellAverageMul U u J - cellSkewCurrent U g F) := by
  have hgu : gradient U u = F - p := by rw [hF]; abel
  rw [gradient_product_eq_cellAverageMul, hgu, cellAverageMul_sub,
    inner_add_left, inner_sub_left] at hJ
  rw [cellAverageMul_inner_move U u (gradient U η) J] at hJ
  have hc := cellSkewCurrent_commutator U g F η
  rw [hR, inner_sub_right]
  simp only [inner_sub_right, inner_neg_right]
  linarith only [hJ, hc]

/-- The second identity of qdens before multiplication by sbar inverse.
All factors of two are retained in the actual residual current. -/
theorem cellResidualCurrent_weak (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ η : Vertex U → ℝ)
    (hF : F = p + gradient U u)
    (hR : R = J - streamOperator U g F)
    (hψ : gradient U ψ = R)
    (hp : cellSkewCurrent U g p = 0)
    (hu : inner ℝ (gradient U (fun x => η x * u x))
      (F + streamOperator U g R) = 0)
    (hJ : inner ℝ (gradient U (fun x => η x * ψ x)) (J - q) = 0)
    (hJu : inner ℝ (gradient U (fun x => η x * u x)) J = 0) :
    inner ℝ (cellAverageMul U η (F - R)) (F - R) -
      (inner ℝ (cellAverageMul U η p) F +
        inner ℝ (cellAverageMul U η (q - streamOperator U g p)) R -
        2 * inner ℝ (cellAverageMul U η p) J) =
      inner ℝ (gradient U η) (cellResidualCurrent U g p q F J R u ψ) := by
  have hd := cellEnergyCurrent_weak U g p q F J R u ψ η hF hR hψ hp hu hJ
  have hc := cellGradientResidual_weak U g p F J R u η hF hR hJu
  have hs := cellAverageMul_inner_swap U η R F
  simp only [cellAverageMul_sub, inner_sub_left] at hd
  unfold cellResidualCurrent
  simp only [cellAverageMul_sub, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right]
  simp only [inner_sub_right, inner_neg_right] at hc
  linarith only [hd, hc, hs]

open FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial

/-- Actual finite-cell energy and residual current identities for the
coefficient-one minimizer. One centred residual potential works for all
vertex tests. No stochastic estimate, source-equation assumption or
zero-boundary condition on that residual is introduced. -/
theorem exists_centered_localCurrent_weak (U : Rect) (g : Face U → ℝ)
    (P : Datum2) :
    let p := datumConstant U (WithLp.fst P)
    let q := datumConstant U (WithLp.snd P)
    let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
    let J := localFlux U 1 one_pos g P
    let R := FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)
    let u := (localPotential U 1 one_pos g P).1
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧ gradient U ψ = R ∧
      ∀ η : Vertex U → ℝ,
        (inner ℝ (cellAverageMul U η F) F +
          inner ℝ (cellAverageMul U η R) R -
          inner ℝ (cellAverageMul U η p) F -
          inner ℝ (cellAverageMul U η (q - streamOperator U g p)) R =
            inner ℝ (gradient U η) (cellEnergyCurrent U g p q F J R u ψ)) ∧
        (inner ℝ (cellAverageMul U η (F - R)) (F - R) -
          (inner ℝ (cellAverageMul U η p) F +
            inner ℝ (cellAverageMul U η (q - streamOperator U g p)) R -
            2 * inner ℝ (cellAverageMul U η p) J) =
              inner ℝ (gradient U η) (cellResidualCurrent U g p q F J R u ψ)) := by
  dsimp only
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let J := localFlux U 1 one_pos g P
  let R := FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)
  let u := (localPotential U 1 one_pos g P).1
  obtain ⟨ψ, hmean, hψ, _⟩ := qjoin_at_one_centered_forall_tests U g P
  refine ⟨ψ, hmean, hψ, ?_⟩
  intro η
  let w : dirichlet U := ⟨fun x => η x * u x, by
    intro x hx
    have hu : u x = 0 := (localPotential U 1 one_pos g P).2 x hx
    simp [hu]⟩
  have hF : F = p + gradient U u := gradient_localPotential U 1 one_pos g P
  have hR : R = J - streamOperator U g F := by
    simp only [R, J, F, FiniteCell.residual, inv_one, one_smul, localFlux]
  have hp : cellSkewCurrent U g p = 0 :=
    cellSkewCurrent_constant U g (WithLp.fst P).ofLp
  have hu : inner ℝ (gradient U (fun x => η x * u x))
      (F + streamOperator U g R) = 0 :=
    localEuler_potential_at_one U g P w
  have hj : J - q ∈ solZero U := localFlux_sub_datum_mem_solZero_at_one U g P
  have hJ : inner ℝ (gradient U (fun x => η x * ψ x)) (J - q) = 0 :=
    hj _ ⟨_, rfl⟩
  have hjw : inner ℝ (gradient U (fun x => η x * u x)) (J - q) = 0 :=
    hj _ ⟨_, rfl⟩
  have hqw : inner ℝ (gradient U (fun x => η x * u x)) q = 0 :=
    datum_constant_sol U (WithLp.snd P) _ ⟨w, rfl⟩
  have hJu : inner ℝ (gradient U (fun x => η x * u x)) J = 0 := by
    rw [inner_sub_right] at hjw
    linarith only [hjw, hqw]
  exact ⟨cellEnergyCurrent_weak U g p q F J R u ψ η hF hR hψ hp hu hJ,
    cellResidualCurrent_weak U g p q F J R u ψ η hF hR hψ hp hu hJ hJu⟩


/-- The indicator of one cell vertex, used only as a test function. -/
def cellVertexIndicator (U : Rect) (x : Vertex U) : Vertex U → ℝ :=
  fun y => if y = x then 1 else 0

/-- The weighted vertex density associated to the edge product AB.
Every incident edge enters with half its edge weight divided by the
vertex weight, exactly as in the manuscript. -/
def cellProductDensity (U : Rect) (A B : EdgeField U) (x : Vertex U) : ℝ :=
  (vertexWeight U x)⁻¹ * ∑ e : Edge U, edgeWeight U e *
    cellEdgeAverage U (cellVertexIndicator U x) e * A e * B e

/-- The adjoint of the weighted finite-cell gradient, including boundary
vertices. The difference of endpoint indicators is the signed incidence. -/
def cellGradientAdjoint (U : Rect) (V : EdgeField U) (x : Vertex U) : ℝ :=
  (vertexWeight U x)⁻¹ * ∑ e : Edge U, edgeWeight U e *
    gradient U (cellVertexIndicator U x) e * V e

theorem cellProductDensity_indicator (U : Rect) (A B : EdgeField U)
    (x : Vertex U) :
    inner ℝ (cellAverageMul U (cellVertexIndicator U x) A) B =
      ((area U)⁻¹ * vertexWeight U x) * cellProductDensity U A B x := by
  rw [inner_eq_edgeInner]
  unfold edgeInner cellProductDensity cellAverageMul
  have hsum : (∑ e : Edge U, edgeWeight U e *
      (cellEdgeAverage U (cellVertexIndicator U x) e * A e) * B e) =
      ∑ e : Edge U, edgeWeight U e *
        cellEdgeAverage U (cellVertexIndicator U x) e * A e * B e := by
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hsum]
  field_simp [(vertexWeight_pos U x).ne', area_ne_zero U]

theorem cellGradientAdjoint_indicator (U : Rect) (V : EdgeField U)
    (x : Vertex U) :
    inner ℝ (gradient U (cellVertexIndicator U x)) V =
      ((area U)⁻¹ * vertexWeight U x) * cellGradientAdjoint U V x := by
  rw [inner_eq_edgeInner]
  unfold edgeInner cellGradientAdjoint
  field_simp [(vertexWeight_pos U x).ne', area_ne_zero U]

/-- The pointwise first local density equation, by a genuine single-vertex
test. No boundary condition on the test is imposed. -/
theorem cellEnergyCurrent_pointwise (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ : Vertex U → ℝ)
    (h : ∀ η : Vertex U → ℝ,
      inner ℝ (cellAverageMul U η F) F +
        inner ℝ (cellAverageMul U η R) R -
        inner ℝ (cellAverageMul U η p) F -
        inner ℝ (cellAverageMul U η (q - streamOperator U g p)) R =
          inner ℝ (gradient U η) (cellEnergyCurrent U g p q F J R u ψ))
    (x : Vertex U) :
    cellProductDensity U F F x + cellProductDensity U R R x =
      cellProductDensity U p F x +
      cellProductDensity U (q - streamOperator U g p) R x +
        cellGradientAdjoint U (cellEnergyCurrent U g p q F J R u ψ) x := by
  have he := h (cellVertexIndicator U x)
  simp only [cellProductDensity_indicator, cellGradientAdjoint_indicator] at he
  have hc : (area U)⁻¹ * vertexWeight U x ≠ 0 :=
    mul_ne_zero (inv_ne_zero (area_ne_zero U)) (vertexWeight_pos U x).ne'
  apply mul_left_cancel₀ hc
  linarith only [he]

/-- The unscaled second local density equation. Multiplication by the
positive inverse normalization gives the second equation in qdens. -/
theorem cellResidualCurrent_pointwise (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ : Vertex U → ℝ)
    (h : ∀ η : Vertex U → ℝ,
      inner ℝ (cellAverageMul U η (F - R)) (F - R) -
        (inner ℝ (cellAverageMul U η p) F +
          inner ℝ (cellAverageMul U η (q - streamOperator U g p)) R -
          2 * inner ℝ (cellAverageMul U η p) J) =
            inner ℝ (gradient U η) (cellResidualCurrent U g p q F J R u ψ))
    (x : Vertex U) :
    cellProductDensity U (F - R) (F - R) x =
      cellProductDensity U p F x +
      cellProductDensity U (q - streamOperator U g p) R x -
      2 * cellProductDensity U p J x +
        cellGradientAdjoint U (cellResidualCurrent U g p q F J R u ψ) x := by
  have he := h (cellVertexIndicator U x)
  simp only [cellProductDensity_indicator, cellGradientAdjoint_indicator] at he
  have hc : (area U)⁻¹ * vertexWeight U x ≠ 0 :=
    mul_ne_zero (inv_ne_zero (area_ne_zero U)) (vertexWeight_pos U x).ne'
  apply mul_left_cancel₀ hc
  linarith only [he]


/-- Both pointwise local density identities for one and the same centred
residual potential of the actual coefficient-one cell minimizer. -/
theorem exists_centered_localCurrent_pointwise (U : Rect) (g : Face U → ℝ)
    (P : Datum2) :
    let p := datumConstant U (WithLp.fst P)
    let q := datumConstant U (WithLp.snd P)
    let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
    let J := localFlux U 1 one_pos g P
    let R := FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)
    let u := (localPotential U 1 one_pos g P).1
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧ gradient U ψ = R ∧
      ∀ x : Vertex U,
        (cellProductDensity U F F x + cellProductDensity U R R x =
          cellProductDensity U p F x +
          cellProductDensity U (q - streamOperator U g p) R x +
          cellGradientAdjoint U (cellEnergyCurrent U g p q F J R u ψ) x) ∧
        (cellProductDensity U (F - R) (F - R) x =
          cellProductDensity U p F x +
          cellProductDensity U (q - streamOperator U g p) R x -
          2 * cellProductDensity U p J x +
          cellGradientAdjoint U (cellResidualCurrent U g p q F J R u ψ) x) := by
  dsimp only
  obtain ⟨ψ, hm, hg, h⟩ := exists_centered_localCurrent_weak U g P
  refine ⟨ψ, hm, hg, ?_⟩
  intro x
  constructor
  · exact cellEnergyCurrent_pointwise U g _ _ _ _ _ _ ψ
      (fun η => (h η).1) x
  · exact cellResidualCurrent_pointwise U g _ _ _ _ _ _ ψ
      (fun η => (h η).2) x


/-- Squared values on the four edges of a face. Its sum is twice the
weighted edge energy, not an unweighted boundary approximation. -/
def cellFaceEdgeSq (U : Rect) (A : EdgeField U) (z : Face U) : ℝ :=
  A (curBottom U z) ^ 2 + A (curTop U z) ^ 2 +
    A (curLeft U z) ^ 2 + A (curRight U z) ^ 2

theorem sum_cellFaceEdgeSq (U : Rect) (A : EdgeField U) :
    (∑ z : Face U, cellFaceEdgeSq U A z) = 2 * unnormalizedEnergy U A := by
  let S : EdgeField U := fun e => A e ^ 2
  have h (z : Face U) : cellFaceEdgeSq U A z =
      2 * (faceA U S z + faceB U S z) := by
    simp only [cellFaceEdgeSq, curBottom, curTop, curLeft, curRight,
      faceA, faceB, S]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_faceA, sum_faceB,
    unnormalizedEnergy_eq]
  simp only [horizontalEnergy, verticalEnergy, S, pow_two, mul_assoc]

private lemma cellFaceEdgeSq_nonneg (U : Rect) (A : EdgeField U) (z : Face U) :
    0 ≤ cellFaceEdgeSq U A z := by
  unfold cellFaceEdgeSq
  positivity

/-- Pairing with an arbitrary edge test, using the exact incidence
multiplicities. This identity is independent of gradient tests. -/
theorem cellSkewCurrent_pairing (U : Rect) (g : Face U → ℝ)
    (A B : EdgeField U) :
    inner ℝ B (cellSkewCurrent U g A) =
      (area U)⁻¹ * ∑ z : Face U,
        (B (curBottom U z) * (g z * (curA0 U A z - curA1 U A z) / 4) -
         B (curLeft U z) * (g z * curA0 U A z / 4) -
         B (curRight U z) * (g z * curA1 U A z / 4)) := by
  rw [inner_eq_edgeInner]
  unfold edgeInner
  have hterm (e : Edge U) :
      edgeWeight U e * B e * cellSkewCurrent U g A e =
        ∑ z : Face U, B e * weightedPlaquetteCurrent U g A z e := by
    unfold cellSkewCurrent
    calc
      _ = B e * ∑ z : Face U, weightedPlaquetteCurrent U g A z e := by
        field_simp [(edgeWeight_pos U e).ne']
      _ = _ := Finset.mul_sum _ _ _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  unfold weightedPlaquetteCurrent
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [current_edge_selector U B (curBottom U z),
    current_edge_selector U B (curLeft U z),
    current_edge_selector U B (curRight U z)]

private lemma current_triple_bound {a b c h H M t X Y : ℝ}
    (hH : 0 ≤ H) (hM : 0 ≤ M) (ht : 0 < t)
    (hh : |h| ≤ H) (ha : |a| ≤ M)
    (hb : b ^ 2 ≤ X) (hc : c ^ 2 ≤ Y) :
    |h * a * b * c| ≤ H * M * ((t * X + t⁻¹ * Y) / 2) := by
  have hX : 0 ≤ X := (sq_nonneg b).trans hb
  have hY : 0 ≤ Y := (sq_nonneg c).trans hc
  have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  have hbc : |b * c| ≤ (t * X + t⁻¹ * Y) / 2 := by
    apply (abs_mul_le_scaled (a := b) (b := c) ht).trans
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hb ht.le)
        (mul_le_mul_of_nonneg_left hc hi)) (by norm_num)
  calc
    _ = |h| * |a| * |b * c| := by simp only [abs_mul]; ring
    _ ≤ H * M * ((t * X + t⁻¹ * Y) / 2) :=
      mul_le_mul (mul_le_mul hh ha (abs_nonneg _) hH) hbc
        (abs_nonneg _) (mul_nonneg hH hM)

private lemma current_face_pairing_bound (U : Rect) (g : Face U → ℝ)
    (A B : EdgeField U) {H M t : ℝ}
    (hH : 0 ≤ H) (hM : 0 ≤ M) (ht : 0 < t)
    (hg : ∀ z, |g z| ≤ H) (hA : ∀ e, |A e| ≤ M) (z : Face U) :
    |B (curBottom U z) * (g z * (curA0 U A z - curA1 U A z) / 4) -
         B (curLeft U z) * (g z * curA0 U A z / 4) -
         B (curRight U z) * (g z * curA1 U A z / 4)| ≤
      H * M * (t * cellFaceEdgeSq U A z + t⁻¹ * cellFaceEdgeSq U B z) := by
  let X := cellFaceEdgeSq U A z
  let Y := cellFaceEdgeSq U B z
  let D := H * M * ((t * X + t⁻¹ * Y) / 2)
  have hXleft : A (curLeft U z) ^ 2 ≤ X := by
    dsimp [X, cellFaceEdgeSq]
    nlinarith only [sq_nonneg (A (curBottom U z)), sq_nonneg (A (curTop U z)),
      sq_nonneg (A (curRight U z))]
  have hXright : A (curRight U z) ^ 2 ≤ X := by
    dsimp [X, cellFaceEdgeSq]
    nlinarith only [sq_nonneg (A (curBottom U z)), sq_nonneg (A (curTop U z)),
      sq_nonneg (A (curLeft U z))]
  have hYbottom : B (curBottom U z) ^ 2 ≤ Y := by
    dsimp [Y, cellFaceEdgeSq]
    nlinarith only [sq_nonneg (B (curTop U z)), sq_nonneg (B (curLeft U z)),
      sq_nonneg (B (curRight U z))]
  have hYleft : B (curLeft U z) ^ 2 ≤ Y := by
    dsimp [Y, cellFaceEdgeSq]
    nlinarith only [sq_nonneg (B (curBottom U z)), sq_nonneg (B (curTop U z)),
      sq_nonneg (B (curRight U z))]
  have hYright : B (curRight U z) ^ 2 ≤ Y := by
    dsimp [Y, cellFaceEdgeSq]
    nlinarith only [sq_nonneg (B (curBottom U z)), sq_nonneg (B (curTop U z)),
      sq_nonneg (B (curLeft U z))]
  have htrip (a b c : Edge U) (hb : A b ^ 2 ≤ X) (hc : B c ^ 2 ≤ Y) :
      |g z * A a * A b * B c| ≤ D :=
    current_triple_bound hH hM ht (hg z) (hA a) hb hc
  have h0 := htrip (curTop U z) (curRight U z) (curBottom U z) hXright hYbottom
  have h1 := htrip (curBottom U z) (curLeft U z) (curBottom U z) hXleft hYbottom
  have h2 := htrip (curTop U z) (curLeft U z) (curBottom U z) hXleft hYbottom
  have h3 := htrip (curBottom U z) (curRight U z) (curBottom U z) hXright hYbottom
  have h4 := htrip (curTop U z) (curRight U z) (curLeft U z) hXright hYleft
  have h5 := htrip (curBottom U z) (curLeft U z) (curLeft U z) hXleft hYleft
  have h6 := htrip (curTop U z) (curLeft U z) (curRight U z) hXleft hYright
  have h7 := htrip (curBottom U z) (curRight U z) (curRight U z) hXright hYright
  let T0 := g z * A (curTop U z) * A (curRight U z) * B (curBottom U z)
  let T1 := g z * A (curBottom U z) * A (curLeft U z) * B (curBottom U z)
  let T2 := g z * A (curTop U z) * A (curLeft U z) * B (curBottom U z)
  let T3 := g z * A (curBottom U z) * A (curRight U z) * B (curBottom U z)
  let T4 := g z * A (curTop U z) * A (curRight U z) * B (curLeft U z)
  let T5 := g z * A (curBottom U z) * A (curLeft U z) * B (curLeft U z)
  let T6 := g z * A (curTop U z) * A (curLeft U z) * B (curRight U z)
  let T7 := g z * A (curBottom U z) * A (curRight U z) * B (curRight U z)
  have he :
      B (curBottom U z) * (g z * (curA0 U A z - curA1 U A z) / 4) -
         B (curLeft U z) * (g z * curA0 U A z / 4) -
         B (curRight U z) * (g z * curA1 U A z / 4) =
      (T0 - T1 - T2 + T3 - T4 + T5 - T6 + T7) / 4 := by
    dsimp [T0,T1,T2,T3,T4,T5,T6,T7,curA0,curA1]
    ring
  rw [he, abs_div, show |(4 : ℝ)| = 4 by norm_num]
  change |T0| ≤ D at h0
  change |T1| ≤ D at h1
  change |T2| ≤ D at h2
  change |T3| ≤ D at h3
  change |T4| ≤ D at h4
  change |T5| ≤ D at h5
  change |T6| ≤ D at h6
  change |T7| ≤ D at h7
  have hh0 := abs_le.mp h0
  have hh1 := abs_le.mp h1
  have hh2 := abs_le.mp h2
  have hh3 := abs_le.mp h3
  have hh4 := abs_le.mp h4
  have hh5 := abs_le.mp h5
  have hh6 := abs_le.mp h6
  have hh7 := abs_le.mp h7
  have hh : |T0 - T1 - T2 + T3 - T4 + T5 - T6 + T7| ≤ 8 * D :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ (8 * D) / 4 := div_le_div_of_nonneg_right hh (by norm_num)
    _ = _ := by dsimp [D,X,Y]; ring

/-- A size-independent scaled pairing bound, obtained by summing the
four-edge energies. This is the same weighted norm as in celk. -/
theorem abs_cellSkewCurrent_pairing_le_scaled (U : Rect) (g : Face U → ℝ)
    (A B : EdgeField U) {H M t : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (ht : 0 < t) (hg : ∀ z, |g z| ≤ H) (hA : ∀ e, |A e| ≤ M) :
    |inner ℝ B (cellSkewCurrent U g A)| ≤
      2 * H * M * (t * ‖A‖ ^ 2 + t⁻¹ * ‖B‖ ^ 2) := by
  rw [cellSkewCurrent_pairing, abs_mul, abs_of_nonneg (inv_nonneg.mpr (area_pos U).le)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (area_pos U).le))
  calc
    _ ≤ (area U)⁻¹ * ∑ z : Face U,
        H * M * (t * cellFaceEdgeSq U A z + t⁻¹ * cellFaceEdgeSq U B z) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ => current_face_pairing_bound U g A B hH hM ht hg hA z)
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by
      have hs : (∑ z : Face U, H * M *
          (t * cellFaceEdgeSq U A z + t⁻¹ * cellFaceEdgeSq U B z)) =
          H * M * (t * (∑ z : Face U, cellFaceEdgeSq U A z) +
            t⁻¹ * ∑ z : Face U, cellFaceEdgeSq U B z) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [hs, sum_cellFaceEdgeSq, sum_cellFaceEdgeSq,
        norm_sq_eq_unnormalizedEnergy, norm_sq_eq_unnormalizedEnergy]
      ring

/-- Quantitative local current bound used in qmom, with universal constant
four, including every boundary edge and all positive rectangular sizes. -/
theorem cellSkewCurrent_norm_le (U : Rect) (g : Face U → ℝ)
    (A : EdgeField U) {H M : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hg : ∀ z, |g z| ≤ H) (hA : ∀ e, |A e| ≤ M) :
    ‖cellSkewCurrent U g A‖ ≤ 4 * H * M * ‖A‖ := by
  let W := cellSkewCurrent U g A
  by_cases hA0 : A = 0
  · subst A
    have hz : cellSkewCurrent U g (0 : EdgeField U) = 0 := by
      funext e
      simp [cellSkewCurrent, weightedPlaquetteCurrent, curA0, curA1]
    simp [hz]
  by_cases hW0 : W = 0
  · change ‖W‖ ≤ _
    rw [hW0, norm_zero]
    positivity
  have ha : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hw : 0 < ‖W‖ := norm_pos_iff.mpr hW0
  have ht : 0 < ‖W‖ / ‖A‖ := div_pos hw ha
  have h := abs_cellSkewCurrent_pairing_le_scaled U g A W hH hM ht hg hA
  change |inner ℝ W W| ≤ _ at h
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  have he : 2 * H * M * ((‖W‖ / ‖A‖) * ‖A‖ ^ 2 +
      (‖W‖ / ‖A‖)⁻¹ * ‖W‖ ^ 2) = ‖W‖ * (4 * H * M * ‖A‖) := by
    field_simp [ha.ne', hw.ne']
    ring
  rw [he] at h
  change ‖W‖ ≤ _
  apply le_of_mul_le_mul_left _ hw
  nlinarith only [h]


/-- The edge average inherits the uniform bound on the vertex potential. -/
theorem abs_cellEdgeAverage_le (U : Rect) (v : Vertex U → ℝ) {M : ℝ}
    (hv : ∀ x, |v x| ≤ M) (e : Edge U) :
    |cellEdgeAverage U v e| ≤ M := by
  unfold cellEdgeAverage
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have h := (abs_add_le (v (leftEndpoint U e)) (v (rightEndpoint U e))).trans
    (add_le_add (hv _) (hv _))
  linarith only [h]

/-- Multiplication by the edge average is bounded in the original weighted
edge norm, with no cell-size factor. -/
theorem cellAverageMul_norm_le (U : Rect) (v : Vertex U → ℝ)
    (A : EdgeField U) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ x, |v x| ≤ M) :
    ‖cellAverageMul U v A‖ ≤ M * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_eq_sum U (cellAverageMul U v A), norm_sq_eq_sum U A]
  have hpoint (e : Edge U) :
      edgeWeight U e * cellAverageMul U v A e * cellAverageMul U v A e ≤
        M ^ 2 * (edgeWeight U e * A e * A e) := by
    have hsq : cellEdgeAverage U v e ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (cellEdgeAverage U v e)]
      exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (abs_cellEdgeAverage_le U v hv e)
    have hp := mul_le_mul_of_nonneg_right hsq
      (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (A e)))
    unfold cellAverageMul
    nlinarith only [hp]
  have hs := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Edge U))) => hpoint e)
  rw [← Finset.mul_sum] at hs
  calc
    _ ≤ (area U)⁻¹ * (M ^ 2 * ∑ e : Edge U, edgeWeight U e * A e * A e) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by ring

/-- The gradient of a bounded potential has the required pointwise bound. -/
theorem abs_gradient_le_two_of_bound (U : Rect) (v : Vertex U → ℝ) {M : ℝ}
    (hv : ∀ x, |v x| ≤ M) (e : Edge U) :
    |gradient U v e| ≤ 2 * M := by
  rw [gradient_eq_endpoints]
  have h := (abs_sub (v (rightEndpoint U e)) (v (leftEndpoint U e))).trans
    (add_le_add (hv _) (hv _))
  linarith only [h]

/-- The normalized fourth edge moment bound used in qmom. The cell
area and edge weights are exactly those of the energy norm. -/
theorem normalized_edgeFourth_le (U : Rect) (A : EdgeField U)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ e, |A e| ≤ M) :
    (area U)⁻¹ * (∑ e : Edge U, edgeWeight U e * A e ^ 4) ≤
      M ^ 2 * ‖A‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  have hpoint (e : Edge U) :
      edgeWeight U e * A e ^ 4 ≤ M ^ 2 * (edgeWeight U e * A e * A e) := by
    have hs : A e ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (A e)]
      exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (hA e)
    have hp := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (A e)))
    nlinarith only [hp]
  have hs := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Edge U))) => hpoint e)
  rw [← Finset.mul_sum] at hs
  calc
    _ ≤ (area U)⁻¹ * (M ^ 2 * ∑ e : Edge U, edgeWeight U e * A e * A e) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by ring

/-- The deterministic fourth-moment estimate for the primal field and
residual of the local cell. The subsequent expectation uses the maximum
estimate and local energy moments, not independence of the two fields. -/
theorem cellPrimalResidualFourth_le (U : Rect) (F R p : EdgeField U)
    (u ψ : Vertex U → ℝ) {P V : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V)
    (hp : ∀ e, |p e| ≤ P) (hu : ∀ x, |u x| ≤ V)
    (hψ : ∀ x, |ψ x| ≤ V) (hF : F = p + gradient U u)
    (hR : R = gradient U ψ) :
    (area U)⁻¹ * (∑ e : Edge U, edgeWeight U e * (F e ^ 4 + R e ^ 4)) ≤
      (P + 2 * V) ^ 2 * (‖F‖ ^ 2 + ‖R‖ ^ 2) := by
  have hMF (e : Edge U) : |F e| ≤ P + 2 * V := by
    rw [hF, edgeField_add_apply]
    exact (abs_add_le _ _).trans
      (add_le_add (hp e) (abs_gradient_le_two_of_bound U u hu e))
  have hMR (e : Edge U) : |R e| ≤ P + 2 * V := by
    rw [hR]
    have h := abs_gradient_le_two_of_bound U ψ hψ e
    linarith only [h, hP]
  have h1 := normalized_edgeFourth_le U F (show 0 ≤ P + 2 * V by positivity) hMF
  have h2 := normalized_edgeFourth_le U R (show 0 ≤ P + 2 * V by positivity) hMR
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [h1,h2]


/-- Uniform current bounds on the actual weighted edge space. The norm of
the constant datum p is bounded by the norm of the primal field (as follows
from orthogonality to the Dirichlet gradient). No probabilistic independence
is required for the later integration of these products. -/
theorem cellEnergyResidualCurrent_norm_le (U : Rect) (g : Face U → ℝ)
    (p q F J R : EdgeField U) (u ψ : Vertex U → ℝ)
    {H V s : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hs : 1 ≤ s)
    (hg : ∀ z, |g z| ≤ H) (hp : ∀ e, |p e| ≤ 2)
    (hpn : ‖p‖ ≤ ‖F‖) (hqn : ‖q‖ ≤ 2 * s)
    (hu : ∀ x, |u x| ≤ V) (hψ : ∀ x, |ψ x| ≤ V)
    (hF : F = p + gradient U u) (hR : R = gradient U ψ)
    (hJ : J = R + streamOperator U g F) :
    ‖cellEnergyCurrent U g p q F J R u ψ‖ +
      ‖s⁻¹ • cellResidualCurrent U g p q F J R u ψ‖ ≤
      160 * (1 + H) * (1 + V) * (‖F‖ + ‖R‖) + 4 * s * V := by
  let E := ‖F‖ + ‖R‖
  let K := streamOperator U g
  let D := cellEnergyCurrent U g p q F J R u ψ
  let G := cellResidualCurrent U g p q F J R u ψ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK (A : EdgeField U) : ‖K A‖ ≤ 2 * H * ‖A‖ :=
    streamOperator_norm_apply_le U g A hg
  have hJE : ‖J‖ ≤ (1 + 2 * H) * E := by
    rw [hJ]
    have h := (norm_add_le R (K F)).trans (add_le_add_right (hK F) _)
    change ‖R + K F‖ ≤ _
    dsimp [E]
    nlinarith only [h, mul_nonneg hH (norm_nonneg R), norm_nonneg F]
  have hFE : ‖F + K R‖ ≤ (1 + 2 * H) * E := by
    have h := (norm_add_le F (K R)).trans (add_le_add_right (hK R) _)
    dsimp [E]
    nlinarith only [h, mul_nonneg hH (norm_nonneg F), norm_nonneg R]
  have hJq : ‖J - q‖ ≤ (1 + 2 * H) * E + 2 * s :=
    (norm_sub_le J q).trans (add_le_add hJE hqn)
  have hMF (e : Edge U) : |F e| ≤ 2 + 2 * V := by
    rw [hF, edgeField_add_apply]
    exact (abs_add_le _ _).trans
      (add_le_add (hp e) (abs_gradient_le_two_of_bound U u hu e))
  have hMR (e : Edge U) : |R e| ≤ 2 * V := by
    rw [hR]
    exact abs_gradient_le_two_of_bound U ψ hψ e
  have hMFR (e : Edge U) : |(F + R) e| ≤ 2 + 4 * V := by
    rw [edgeField_add_apply]
    have h := (abs_add_le (F e) (R e)).trans (add_le_add (hMF e) (hMR e))
    linarith only [h]
  have hMpR (e : Edge U) : |(p + R) e| ≤ 2 + 4 * V := by
    rw [edgeField_add_apply]
    have h := (abs_add_le (p e) (R e)).trans (add_le_add (hp e) (hMR e))
    linarith only [h,hV]
  have hMF' (e : Edge U) : |F e| ≤ 2 + 4 * V := by
    linarith only [hMF e,hV]
  have hM : 0 ≤ 2 + 4 * V := by positivity
  have hc : 0 ≤ 4 * H * (2 + 4 * V) := by positivity
  let L := 4 * H * (2 + 4 * V) * E
  have hWF : ‖cellSkewCurrent U g F‖ ≤ L :=
    (cellSkewCurrent_norm_le U g F hH hM hg hMF').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg R)) hc)
  have hWFR : ‖cellSkewCurrent U g (F + R)‖ ≤ L :=
    (cellSkewCurrent_norm_le U g (F + R) hH hM hg hMFR).trans
      (mul_le_mul_of_nonneg_left (norm_add_le F R) hc)
  have hWpR : ‖cellSkewCurrent U g (p + R)‖ ≤ L :=
    (cellSkewCurrent_norm_le U g (p + R) hH hM hg hMpR).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le p R).trans
        (add_le_add_left hpn _)) hc)
  let A := cellAverageMul U u (F + K R)
  let B := cellAverageMul U ψ (J - q)
  have hA : ‖A‖ ≤ V * ((1 + 2 * H) * E) :=
    (cellAverageMul_norm_le U u (F + K R) hV hu).trans
      (mul_le_mul_of_nonneg_left hFE hV)
  have hB : ‖B‖ ≤ V * ((1 + 2 * H) * E + 2 * s) :=
    (cellAverageMul_norm_le U ψ (J - q) hV hψ).trans
      (mul_le_mul_of_nonneg_left hJq hV)
  have hD : ‖D‖ ≤ ‖A‖ + ‖B‖ + ‖cellSkewCurrent U g (F + R)‖ +
      ‖cellSkewCurrent U g F‖ + ‖cellSkewCurrent U g (p + R)‖ := by
    change ‖-A - B - cellSkewCurrent U g (F + R) +
        cellSkewCurrent U g F + cellSkewCurrent U g (p + R)‖ ≤ _
    calc
      _ ≤ ‖-A - B - cellSkewCurrent U g (F + R) +
        cellSkewCurrent U g F‖ + ‖cellSkewCurrent U g (p + R)‖ :=
          norm_add_le _ _
      _ ≤ ‖-A - B - cellSkewCurrent U g (F + R)‖ +
        ‖cellSkewCurrent U g F‖ + ‖cellSkewCurrent U g (p + R)‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖-A - B‖ + ‖cellSkewCurrent U g (F + R)‖ +
        ‖cellSkewCurrent U g F‖ + ‖cellSkewCurrent U g (p + R)‖ :=
          add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
      _ ≤ _ := by
        rw [← norm_neg A]
        exact add_le_add_left (add_le_add_left (add_le_add_left
          (norm_sub_le (-A) B) _) _) _
  have hG : ‖G‖ ≤ ‖D‖ + 2 * ‖cellAverageMul U u J‖ +
      2 * ‖cellSkewCurrent U g F‖ := by
    change ‖D + (2 : ℝ) • cellAverageMul U u J +
      (2 : ℝ) • cellSkewCurrent U g F‖ ≤ _
    calc
      _ ≤ ‖D + (2 : ℝ) • cellAverageMul U u J‖ +
        ‖(2 : ℝ) • cellSkewCurrent U g F‖ := norm_add_le _ _
      _ ≤ ‖D‖ + ‖(2 : ℝ) • cellAverageMul U u J‖ +
        ‖(2 : ℝ) • cellSkewCurrent U g F‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ = _ := by simp [norm_smul]
  have hUj : ‖cellAverageMul U u J‖ ≤ V * ((1 + 2 * H) * E) :=
    (cellAverageMul_norm_le U u J hV hu).trans
      (mul_le_mul_of_nonneg_left hJE hV)
  have hsinv : s⁻¹ ≤ 1 := by
    have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs
    calc
      s⁻¹ = s⁻¹ * 1 := by ring
      _ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hsp.le)
      _ = 1 := inv_mul_cancel₀ hsp.ne'
  have hscale : ‖s⁻¹ • G‖ ≤ ‖G‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ s))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsinv (norm_nonneg G)
  change ‖D‖ + ‖s⁻¹ • G‖ ≤ _
  have htotal : ‖D‖ + ‖s⁻¹ • G‖ ≤
      6 * V * ((1 + 2 * H) * E) + 8 * L + 4 * s * V := by
    linarith only [hD,hG,hscale,hA,hB,hWF,hWFR,hWpR,hUj]
  apply htotal.trans
  dsimp [L]
  change 6 * V * ((1 + 2 * H) * E) +
      8 * (4 * H * (2 + 4 * V) * E) + 4 * s * V ≤
      160 * (1 + H) * (1 + V) * E + 4 * s * V
  nlinarith only [hE, mul_nonneg hV hE, mul_nonneg hH hE,
    mul_nonneg (mul_nonneg hH hV) hE]


/-- Exact incidence sum with the half weights on sides and quarter weights
at corners. This identity uses the same adjacent averaging formula as celk. -/
theorem sum_weighted_cellEdgeAverage (U : Rect) (v : Vertex U → ℝ) :
    (∑ e : Edge U, edgeWeight U e * cellEdgeAverage U v e) =
      2 * ∑ x : Vertex U, vertexWeight U x * v x := by
  classical
  rw [Fintype.sum_sum_type]
  have hH : (∑ e : HEdge U, edgeWeight U (Sum.inl e) *
      cellEdgeAverage U v (Sum.inl e)) =
      ∑ x : Vertex U, vertexWeight U x * v x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he := sum_adjacent_average_fin U.hm (fun i => v (i,j))
    simp only [edgeWeight, cellEdgeAverage, leftEndpoint, rightEndpoint,
      vertexWeight]
    calc
      _ = coordWeight U.n j *
          (∑ i : Fin U.m, (v (i.castSucc,j) + v (i.succ,j)) / 2) := by
        rw [Finset.mul_sum]
      _ = _ := by
        rw [he, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hV : (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
      cellEdgeAverage U v (Sum.inr e)) =
      ∑ x : Vertex U, vertexWeight U x * v x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have he := sum_adjacent_average_fin U.hn (fun j => v (i,j))
    simp only [edgeWeight, cellEdgeAverage, leftEndpoint, rightEndpoint,
      vertexWeight]
    calc
      _ = coordWeight U.m i *
          (∑ j : Fin U.n, (v (i,j.castSucc) + v (i,j.succ)) / 2) := by
        rw [Finset.mul_sum]
      _ = _ := by
        rw [he, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hH,hV]
  ring

private lemma cellVertexIndicator_sum (U : Rect) (y : Vertex U) :
    (∑ x : Vertex U, cellVertexIndicator U x y) = 1 := by
  classical
  rw [Finset.sum_eq_single y]
  · simp [cellVertexIndicator]
  · intro x _ hx
    simp [cellVertexIndicator, Ne.symm hx]
  · simp

private lemma cellEdgeAverage_indicator_sum (U : Rect) (e : Edge U) :
    (∑ x : Vertex U, cellEdgeAverage U (cellVertexIndicator U x) e) = 1 := by
  unfold cellEdgeAverage
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, cellVertexIndicator_sum]
  norm_num

private lemma cellEdgeAverage_indicator_nonneg (U : Rect) (x : Vertex U)
    (e : Edge U) :
    0 ≤ cellEdgeAverage U (cellVertexIndicator U x) e := by
  unfold cellEdgeAverage cellVertexIndicator
  split <;> split <;> norm_num

private lemma sum_weighted_cellEdgeAverage_indicator (U : Rect) (x : Vertex U) :
    (∑ e : Edge U, edgeWeight U e *
      cellEdgeAverage U (cellVertexIndicator U x) e) = 2 * vertexWeight U x := by
  rw [sum_weighted_cellEdgeAverage]
  congr 1
  classical
  rw [Finset.sum_eq_single x]
  · simp [cellVertexIndicator]
  · intro y _ hy
    simp [cellVertexIndicator, hy]
  · simp

/-- Weighted edge-to-vertex averaging is bounded in L2, including the
nonzero boundary tests. We retain the exact factor 2 in the squared norm
for the two positive edge directions. -/
theorem cellProductDensity_vertexSq_le (U : Rect) (A B : EdgeField U) :
    (∑ x : Vertex U, vertexWeight U x * cellProductDensity U A B x ^ 2) ≤
      2 * ∑ e : Edge U, edgeWeight U e * (A e * B e) ^ 2 := by
  classical
  let c (x : Vertex U) (e : Edge U) :=
    edgeWeight U e * cellEdgeAverage U (cellVertexIndicator U x) e
  let T (x : Vertex U) := ∑ e : Edge U, c x e * (A e * B e)
  let S (x : Vertex U) := ∑ e : Edge U, c x e * (A e * B e) ^ 2
  have hc (x : Vertex U) (e : Edge U) : 0 ≤ c x e :=
    mul_nonneg (edgeWeight_pos U e).le (cellEdgeAverage_indicator_nonneg U x e)
  have hmass (x : Vertex U) : (∑ e : Edge U, c x e) = 2 * vertexWeight U x :=
    sum_weighted_cellEdgeAverage_indicator U x
  have hden (x : Vertex U) : cellProductDensity U A B x =
      (vertexWeight U x)⁻¹ * T x := by
    unfold cellProductDensity T c
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hpoint (x : Vertex U) :
      vertexWeight U x * cellProductDensity U A B x ^ 2 ≤ 2 * S x := by
    let w := vertexWeight U x
    let a := T x / (2 * w)
    have hw : 0 < w := vertexWeight_pos U x
    have hsum : 0 ≤ ∑ e : Edge U, c x e * (A e * B e - a) ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hc x e) (sq_nonneg _)
    have hexpand : (∑ e : Edge U, c x e * (A e * B e - a) ^ 2) =
        S x - 2 * a * T x + a ^ 2 * (2 * w) := by
      have he (e : Edge U) : c x e * (A e * B e - a) ^ 2 =
          c x e * (A e * B e) ^ 2 - (2 * a) * (c x e * (A e * B e)) +
            a ^ 2 * c x e := by ring
      simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hmass]
    rw [hexpand] at hsum
    have ha : T x = 2 * w * a := by
      dsimp [a]
      field_simp [hw.ne']
    have hS : 2 * w * a ^ 2 ≤ S x := by
      rw [ha] at hsum
      nlinarith only [hsum]
    rw [hden, ha]
    change w * (w⁻¹ * (2 * w * a)) ^ 2 ≤ 2 * S x
    have he : w⁻¹ * (2 * w * a) = 2 * a := by
      field_simp [hw.ne']
    rw [he]
    nlinarith only [hS]
  calc
    _ ≤ ∑ x : Vertex U, 2 * S x := Finset.sum_le_sum (fun x _ => hpoint x)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      unfold S c
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      have h (x : Vertex U) :
          edgeWeight U e * cellEdgeAverage U (cellVertexIndicator U x) e *
            (A e * B e) ^ 2 =
          (edgeWeight U e * (A e * B e) ^ 2) *
            cellEdgeAverage U (cellVertexIndicator U x) e := by ring
      simp_rw [h]
      rw [← Finset.mul_sum, cellEdgeAverage_indicator_sum, mul_one]

/-- The density of AB has weighted normalized second moment at most
2 M² times the original energy of B if A is uniformly bounded by M. -/
theorem cellProductDensity_normalized_sq_le (U : Rect) (A B : EdgeField U)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ e, |A e| ≤ M) :
    (area U)⁻¹ * (∑ x : Vertex U,
      vertexWeight U x * cellProductDensity U A B x ^ 2) ≤
      2 * M ^ 2 * ‖B‖ ^ 2 := by
  have hs : (∑ e : Edge U, edgeWeight U e * (A e * B e) ^ 2) ≤
      M ^ 2 * unnormalizedEnergy U B := by
    unfold unnormalizedEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have ha : A e ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (A e)]
      exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (hA e)
    have hb := mul_le_mul_of_nonneg_right ha
      (mul_nonneg (edgeWeight_pos U e).le (sq_nonneg (B e)))
    nlinarith only [hb]
  calc
    _ ≤ (area U)⁻¹ * (2 * ∑ e : Edge U, edgeWeight U e * (A e * B e) ^ 2) :=
      mul_le_mul_of_nonneg_left (cellProductDensity_vertexSq_le U A B)
        (inv_nonneg.mpr (area_pos U).le)
    _ ≤ (area U)⁻¹ * (2 * (M ^ 2 * unnormalizedEnergy U B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num))
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by rw [norm_sq_eq_unnormalizedEnergy]; ring


/-- The normalized vertex density has exactly the original edge pairing
as its mean, with no boundary loss. -/
theorem cellProductDensity_mean_eq_inner (U : Rect) (A B : EdgeField U) :
    (area U)⁻¹ * (∑ x : Vertex U, vertexWeight U x *
      cellProductDensity U A B x) = inner ℝ A B := by
  classical
  rw [inner_eq_edgeInner]
  unfold edgeInner
  congr 1
  have hp (x : Vertex U) :
      vertexWeight U x * cellProductDensity U A B x =
        ∑ e : Edge U, edgeWeight U e *
          cellEdgeAverage U (cellVertexIndicator U x) e * A e * B e := by
    unfold cellProductDensity
    rw [← mul_assoc, mul_inv_cancel₀ (vertexWeight_pos U x).ne', one_mul]
  simp_rw [hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = (edgeWeight U e * A e * B e) *
        ∑ x : Vertex U, cellEdgeAverage U (cellVertexIndicator U x) e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [cellEdgeAverage_indicator_sum, mul_one]

/-- The weighted finite-cell divergence has exactly zero total mass.
This includes every boundary vertex. -/
theorem sum_weighted_cellGradientAdjoint_eq_zero (U : Rect) (V : EdgeField U) :
    (∑ x : Vertex U, vertexWeight U x * cellGradientAdjoint U V x) = 0 := by
  classical
  have hp (x : Vertex U) :
      vertexWeight U x * cellGradientAdjoint U V x =
        ∑ e : Edge U, edgeWeight U e *
          gradient U (cellVertexIndicator U x) e * V e := by
    unfold cellGradientAdjoint
    rw [← mul_assoc, mul_inv_cancel₀ (vertexWeight_pos U x).ne', one_mul]
  simp_rw [hp]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  calc
    _ = (edgeWeight U e * V e) *
        ∑ x : Vertex U, gradient U (cellVertexIndicator U x) e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = 0 := by
      have h : (∑ x : Vertex U, gradient U (cellVertexIndicator U x) e) = 0 := by
        cases e with
        | inl e =>
          simp only [gradient_h, Finset.sum_sub_distrib,
            cellVertexIndicator_sum, sub_self]
        | inr e =>
          simp only [gradient_v, Finset.sum_sub_distrib,
            cellVertexIndicator_sum, sub_self]
      rw [h, mul_zero]

private lemma current_face_pairing_bound_test (U : Rect) (g : Face U → ℝ)
    (A B : EdgeField U) {H L : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hg : ∀ z, |g z| ≤ H) (hB : ∀ e, |B e| ≤ L) (z : Face U) :
    |B (curBottom U z) * (g z * (curA0 U A z - curA1 U A z) / 4) -
         B (curLeft U z) * (g z * curA0 U A z / 4) -
         B (curRight U z) * (g z * curA1 U A z / 4)| ≤
      2 * H * L * cellFaceEdgeSq U A z := by
  let X := cellFaceEdgeSq U A z
  let D := H * L * X
  have hXt : A (curTop U z)^2 ≤ X := by
    dsimp [X,cellFaceEdgeSq]
    nlinarith only [sq_nonneg (A (curBottom U z)),sq_nonneg (A (curLeft U z)),sq_nonneg (A (curRight U z))]
  have hXb : A (curBottom U z)^2 ≤ X := by
    dsimp [X,cellFaceEdgeSq]
    nlinarith only [sq_nonneg (A (curTop U z)),sq_nonneg (A (curLeft U z)),sq_nonneg (A (curRight U z))]
  have hXl : A (curLeft U z)^2 ≤ X := by
    dsimp [X,cellFaceEdgeSq]
    nlinarith only [sq_nonneg (A (curTop U z)),sq_nonneg (A (curBottom U z)),sq_nonneg (A (curRight U z))]
  have hXr : A (curRight U z)^2 ≤ X := by
    dsimp [X,cellFaceEdgeSq]
    nlinarith only [sq_nonneg (A (curTop U z)),sq_nonneg (A (curBottom U z)),sq_nonneg (A (curLeft U z))]
  have htrip (a b c : Edge U) (ha : A a ^ 2 ≤ X) (hb : A b ^ 2 ≤ X) :
      |g z * A a * A b * B c| ≤ D := by
    have h := current_triple_bound hH hL (show (0:ℝ)<1 by norm_num) (hg z) (hB c) ha hb
    rw [show g z * A a * A b * B c = g z * B c * A a * A b by ring]
    calc
      _ ≤ H * L * ((1 * X + (1:ℝ)⁻¹ * X) / 2) := h
      _ = D := by dsimp [D]; ring
  have h0 := htrip (curTop U z) (curRight U z) (curBottom U z) hXt hXr
  have h1 := htrip (curBottom U z) (curLeft U z) (curBottom U z) hXb hXl
  have h2 := htrip (curTop U z) (curLeft U z) (curBottom U z) hXt hXl
  have h3 := htrip (curBottom U z) (curRight U z) (curBottom U z) hXb hXr
  have h4 := htrip (curTop U z) (curRight U z) (curLeft U z) hXt hXr
  have h5 := htrip (curBottom U z) (curLeft U z) (curLeft U z) hXb hXl
  have h6 := htrip (curTop U z) (curLeft U z) (curRight U z) hXt hXl
  have h7 := htrip (curBottom U z) (curRight U z) (curRight U z) hXb hXr
  let T0 := g z * A (curTop U z) * A (curRight U z) * B (curBottom U z)
  let T1 := g z * A (curBottom U z) * A (curLeft U z) * B (curBottom U z)
  let T2 := g z * A (curTop U z) * A (curLeft U z) * B (curBottom U z)
  let T3 := g z * A (curBottom U z) * A (curRight U z) * B (curBottom U z)
  let T4 := g z * A (curTop U z) * A (curRight U z) * B (curLeft U z)
  let T5 := g z * A (curBottom U z) * A (curLeft U z) * B (curLeft U z)
  let T6 := g z * A (curTop U z) * A (curLeft U z) * B (curRight U z)
  let T7 := g z * A (curBottom U z) * A (curRight U z) * B (curRight U z)
  have he :
      B (curBottom U z) * (g z * (curA0 U A z - curA1 U A z) / 4) -
         B (curLeft U z) * (g z * curA0 U A z / 4) -
         B (curRight U z) * (g z * curA1 U A z / 4) =
      (T0 - T1 - T2 + T3 - T4 + T5 - T6 + T7) / 4 := by
    dsimp [T0,T1,T2,T3,T4,T5,T6,T7,curA0,curA1]
    ring
  rw [he, abs_div, show |(4 : ℝ)| = 4 by norm_num]
  change |T0| ≤ D at h0
  change |T1| ≤ D at h1
  change |T2| ≤ D at h2
  change |T3| ≤ D at h3
  change |T4| ≤ D at h4
  change |T5| ≤ D at h5
  change |T6| ≤ D at h6
  change |T7| ≤ D at h7
  have hh0 := abs_le.mp h0
  have hh1 := abs_le.mp h1
  have hh2 := abs_le.mp h2
  have hh3 := abs_le.mp h3
  have hh4 := abs_le.mp h4
  have hh5 := abs_le.mp h5
  have hh6 := abs_le.mp h6
  have hh7 := abs_le.mp h7
  have hh : |T0 - T1 - T2 + T3 - T4 + T5 - T6 + T7| ≤ 8 * D :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ (8 * D) / 4 := div_le_div_of_nonneg_right hh (by norm_num)
    _ = _ := by dsimp [D,X]; ring

/-- Bound the localized skew contribution using only a uniform bound on
the edge test, not a maximum bound on the gradient being tested. -/
theorem abs_cellSkewCurrent_pairing_le_of_test_bound (U : Rect)
    (g : Face U → ℝ) (A B : EdgeField U) {H L : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hg : ∀ z, |g z| ≤ H) (hB : ∀ e, |B e| ≤ L) :
    |inner ℝ B (cellSkewCurrent U g A)| ≤ 4*H*L*‖A‖^2 := by
  rw [cellSkewCurrent_pairing,abs_mul,abs_of_nonneg (inv_nonneg.mpr (area_pos U).le)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (area_pos U).le))
  calc
    _ ≤ (area U)⁻¹ * ∑ z : Face U, 2*H*L*cellFaceEdgeSq U A z :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ => current_face_pairing_bound_test U g A B hH hL hg hB z)
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by
      rw [← Finset.mul_sum,sum_cellFaceEdgeSq,norm_sq_eq_unnormalizedEnergy]
      ring

/-- The skew part of the localized adjoint energy has the correct
first-difference factor on the cutoff. -/
theorem abs_localized_stream_le (U : Rect) (g : Face U → ℝ)
    (A : EdgeField U) (χ : Vertex U → ℝ) {H L : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hg : ∀ z, |g z| ≤ H) (hχ : ∀ e, |gradient U χ e| ≤ L) :
    |inner ℝ (cellAverageMul U χ A) (streamOperator U g A)| ≤
      4*H*L*‖A‖^2 := by
  rw [cellSkewCurrent_commutator]
  exact abs_cellSkewCurrent_pairing_le_of_test_bound U g A (gradient U χ) hH hL hg hχ


end

end SquareIce.CellGrid.Rect
