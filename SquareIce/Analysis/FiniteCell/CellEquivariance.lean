import SquareIce.Analysis.FiniteCell.CellSignSymmetry

/-! Equivariance of the minimiser and the coarse response under isometries. -/

open scoped BigOperators InnerProductSpace Matrix

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- An arbitrary candidate with the zero-Dirichlet Euler equation is the
unique affine finite-cell minimizer. -/
lemma eq_primalMinimizer_of_euler
    {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (X : PairSpace E)
    (hmem : constantMap c Q - X ∈ pairSubspace U S)
    (heuler : ∀ v ∈ pairSubspace U S,
      inner ℝ (residualTransform ν hν K X) (residualTransform ν hν K v) = 0) :
    X = primalMinimizer ν hν K c U S Q := by
  let M := primalMinimizer ν hν K c U S Q
  have hM : constantMap c Q - M ∈ pairSubspace U S :=
    constant_sub_primalMinimizer_mem ν hν K c U S Q
  have hv : M - X ∈ pairSubspace U S := by
    have h := (pairSubspace U S).sub_mem hM hmem
    have h' := (pairSubspace U S).neg_mem h
    convert h' using 1 <;> module
  have hMe := primalMinimizer_euler ν hν K c U S Q (M - X) hv
  change inner ℝ (residualTransform ν hν K M)
    (residualTransform ν hν K (M - X)) = 0 at hMe
  have hXe := heuler (M - X) hv
  have hMe' : inner ℝ M ((cellOperator ν K) (M - X)) = 0 := by
    rw [← inner_cellOperator ν hν K]
    exact hMe
  have hXe' : inner ℝ X ((cellOperator ν K) (M - X)) = 0 := by
    rw [← inner_cellOperator ν hν K]
    exact hXe
  have hz : inner ℝ (residualTransform ν hν K (M - X))
      (residualTransform ν hν K (M - X)) = 0 := by
    rw [inner_cellOperator, inner_sub_left, hMe', hXe', sub_zero]
  have hzero : residualTransform ν hν K (M - X) = 0 := inner_self_eq_zero.mp hz
  have hMX : M - X = 0 := (residualTransform ν hν K).injective (by
    simpa using hzero)
  exact (sub_eq_zero.mp hMX).symm

/-- A datum with prescribed potential and zero flux. -/
def potentialDatum (p : Fin 2 → ℝ) : Datum2 := pair (WithLp.toLp 2 p) 0

/-- Componentwise action of a linear equivalence on the L² pair space. -/
def pairEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E ≃ₗ[ℝ] E) : PairSpace E ≃ₗ[ℝ] PairSpace E where
  toFun x := pair (R (WithLp.fst x)) (R (WithLp.snd x))
  invFun x := pair (R.symm (WithLp.fst x)) (R.symm (WithLp.snd x))
  left_inv x := by apply pair_ext <;> simp
  right_inv x := by apply pair_ext <;> simp
  map_add' x y := by apply pair_ext <;> simp [map_add]
  map_smul' c x := by apply pair_ext <;> simp [map_smul]

lemma inner_pairEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E ≃ₗ[ℝ] E) (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (x y : PairSpace E) : inner ℝ (pairEquiv R x) (pairEquiv R y) = inner ℝ x y := by
  change inner ℝ (R (WithLp.fst x)) (R (WithLp.fst y)) +
    inner ℝ (R (WithLp.snd x)) (R (WithLp.snd y)) = _
  rw [hR, hR]
  rfl

lemma pairEquiv_residualTransform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : E ≃ₗ[ℝ] E) (ν : ℝ) (hν : 0 < ν) (K K' : E →ₗ[ℝ] E)
    (hK : ∀ x, R (K x) = K' (R x)) (x : PairSpace E) :
    pairEquiv R (residualTransform ν hν K x) =
      residualTransform ν hν K' (pairEquiv R x) := by
  apply pair_ext
  · change R (Real.sqrt ν • WithLp.fst x) = Real.sqrt ν • R (WithLp.fst x)
    rw [map_smul]
  · change R (Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x))) =
      Real.sqrt ν⁻¹ • (R (WithLp.snd x) - K' (R (WithLp.fst x)))
    rw [map_smul, map_sub, hK]

lemma pairEquiv_constantMap {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (R : E ≃ₗ[ℝ] E) (RD : D ≃ₗ[ℝ] D)
    (c c' : D →ₗ[ℝ] E) (hC : ∀ d, R (c d) = c' (RD d)) (Q : PairSpace D) :
    pairEquiv R (constantMap c Q) = constantMap c' (pairEquiv RD Q) := by
  apply pair_ext <;> exact hC _

/-- Equivariance of the unique minimizer, with exact variation-space
invariance rather than merely an energy upper bound. -/
lemma primalMinimizer_pairEquiv {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (R : E ≃ₗ[ℝ] E) (RD : D ≃ₗ[ℝ] D)
    (ν : ℝ) (hν : 0 < ν) (K K' : E →ₗ[ℝ] E) (c c' : D →ₗ[ℝ] E)
    (U U' S S' : Submodule ℝ E)
    (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (hC : ∀ d, R (c d) = c' (RD d))
    (hU : ∀ u, R u ∈ U' ↔ u ∈ U) (hS : ∀ j, R j ∈ S' ↔ j ∈ S)
    (hK : ∀ x, R (K x) = K' (R x)) (Q : PairSpace D) :
    pairEquiv R (primalMinimizer ν hν K c U S Q) =
      primalMinimizer ν hν K' c' U' S' (pairEquiv RD Q) := by
  apply eq_primalMinimizer_of_euler ν hν K' c' U' S'
  · have hd := constant_sub_primalMinimizer_mem ν hν K c U S Q
    have hRmem : pairEquiv R (constantMap c Q - primalMinimizer ν hν K c U S Q) ∈
        pairSubspace U' S' := by
      exact ⟨(hU _).mpr hd.1, (hS _).mpr hd.2⟩
    rw [map_sub, pairEquiv_constantMap R RD c c' hC] at hRmem
    exact hRmem
  · intro v hv
    let w := (pairEquiv R).symm v
    have hw : w ∈ pairSubspace U S := by
      have hRv : pairEquiv R w ∈ pairSubspace U' S' := by
        rw [show pairEquiv R w = v from (pairEquiv R).apply_symm_apply v]
        exact hv
      exact ⟨(hU _).mp hRv.1, (hS _).mp hRv.2⟩
    have he := primalMinimizer_euler ν hν K c U S Q w hw
    calc
      inner ℝ
          (residualTransform ν hν K'
            (pairEquiv R (primalMinimizer ν hν K c U S Q)))
          (residualTransform ν hν K' v) =
          inner ℝ (pairEquiv R (residualTransform ν hν K
            (primalMinimizer ν hν K c U S Q)))
            (pairEquiv R (residualTransform ν hν K w)) := by
              rw [← show pairEquiv R w = v from (pairEquiv R).apply_symm_apply v,
                ← pairEquiv_residualTransform R ν hν K K' hK,
                ← pairEquiv_residualTransform R ν hν K K' hK]
      _ = inner ℝ (residualTransform ν hν K
            (primalMinimizer ν hν K c U S Q))
          (residualTransform ν hν K w) := inner_pairEquiv R hR _ _
      _ = 0 := he

/-- Coarse-response covariance transported by the same equivalences. -/
lemma coarseOperator_pairEquiv_inner {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (R : E ≃ₗ[ℝ] E) (RD : D ≃ₗ[ℝ] D)
    (ν : ℝ) (hν : 0 < ν) (K K' : E →ₗ[ℝ] E) (c c' : D →ₗ[ℝ] E)
    (U U' S S' : Submodule ℝ E)
    (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (hC : ∀ d, R (c d) = c' (RD d))
    (hU : ∀ u, R u ∈ U' ↔ u ∈ U) (hS : ∀ j, R j ∈ S' ↔ j ∈ S)
    (hK : ∀ x, R (K x) = K' (R x)) (P Q : PairSpace D) :
    inner ℝ (pairEquiv RD P) (coarseOperator ν hν K' c' U' S' (pairEquiv RD Q)) =
      inner ℝ P (coarseOperator ν hν K c U S Q) := by
  rw [coarseOperator_inner, ← inner_cellOperator ν hν K',
    ← primalMinimizer_pairEquiv R RD ν hν K K' c c' U U' S S' hR hC hU hS hK,
    ← primalMinimizer_pairEquiv R RD ν hν K K' c c' U U' S S' hR hC hU hS hK,
    ← pairEquiv_residualTransform R ν hν K K' hK,
    ← pairEquiv_residualTransform R ν hν K K' hK,
    inner_pairEquiv R hR, inner_cellOperator, ← coarseOperator_inner]

end

end SquareIce.FiniteCell.CelisoCorner
