import SquareIce.Analysis.CellJoinedGraph
import SquareIce.InfiniteVolume.StationaryCellTrial

/-!
# The actual two-copy cell Euler identity `(qjoin)`

This file proves the deterministic finite-cell identity at symmetric
coefficient one.  The fields come from the actual rectangular-cell minimizer;
the residual potential is constructed from `FiniteCell.residual_mem_pot`.
No nonnegativity or masked-rate assertion is made here.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The minimizing residual has a potential representative on the actual cell. -/
theorem exists_gradient_localResidual_at_one (U : Rect) (g : Face U → ℝ)
    (P : Datum2) :
    ∃ ψ : Vertex U → ℝ, gradient U ψ =
      FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) := by
  exact residual_mem_pot 1 one_pos (streamOperator U g) (datumConstant U)
    (pot U) (potZero U) P

/-- The first (`u`) variation of the actual cell minimizer at coefficient one. -/
theorem localEuler_potential_at_one (U : Rect) (g : Face U → ℝ) (P : Datum2)
    (w : dirichlet U) :
    inner ℝ (dirichletGradient U w)
      (WithLp.fst (localPrimalMinimizer U 1 one_pos g P) +
        streamOperator U g (FiniteCell.residual 1 (streamOperator U g)
          (localPrimalMinimizer U 1 one_pos g P))) = 0 := by
  let K := streamOperator U g
  let M := localPrimalMinimizer U 1 one_pos g P
  have hw : pair (dirichletGradient U w) (0 : EdgeField U) ∈
      pairSubspace (potZero U) (solZero U) := by
    exact ⟨⟨w, rfl⟩, (solZero U).zero_mem⟩
  have he := primalMinimizer_euler_operator 1 one_pos K (datumConstant U)
    (potZero U) (solZero U) P (pair (dirichletGradient U w) 0) hw
  change inner ℝ (pair (dirichletGradient U w) 0)
    (cellOperator 1 K M) = 0 at he
  simp only [inner_pair_left, inner_zero_left, add_zero] at he
  change inner ℝ (dirichletGradient U w) (WithLp.fst (cellOperator 1 K M)) = 0 at he
  rw [cellOperator_fst, show K.adjoint = -K from stream_skewAdjoint U g] at he
  simpa only [one_smul, inv_one, LinearMap.neg_apply, map_neg, sub_neg_eq_add,
    FiniteCell.residual, K, M] using he

/-- The flux defect is orthogonal to every (not necessarily Dirichlet) gradient. -/
theorem localFlux_sub_datum_mem_solZero_at_one (U : Rect) (g : Face U → ℝ)
    (P : Datum2) :
    localFlux U 1 one_pos g P - datumConstant U (WithLp.snd P) ∈ solZero U := by
  have h := (localVariation_mem U 1 one_pos g P).2
  change datumConstant U (WithLp.snd P) - localFlux U 1 one_pos g P ∈
    solZero U at h
  simpa only [neg_sub] using (solZero U).neg_mem h

/-- Algebraic and orthogonality core of `(qjoin)`, written with the source's
`v,w` tests.  Here `w` is zero on the boundary, while `v` is unrestricted. -/
theorem qjoin_vw_at_one (U : Rect) (g : Face U → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (F J R B : EdgeField U) (u w : dirichlet U)
    (v ψ : Vertex U → ℝ)
    (hF : F = datumConstant U p + dirichletGradient U u)
    (hR : R = J - streamOperator U g F)
    (hB : B = datumConstant U q - streamOperator U g (datumConstant U p))
    (hψ : gradient U ψ = R)
    (hEuler : inner ℝ (dirichletGradient U w)
      (F + streamOperator U g R) = 0)
    (hJ : J - datumConstant U q ∈ solZero U) :
    (1 / 2 : ℝ) *
        (inner ℝ (gradient U (v + w.1))
          (gradient U (ψ + u.1) + streamOperator U g (gradient U (ψ + u.1))) +
         inner ℝ (gradient U (v - w.1))
          (gradient U (ψ - u.1) - streamOperator U g (gradient U (ψ - u.1)))) =
      (1 / 2 : ℝ) *
        (inner ℝ (gradient U (v + w.1)) B +
         inner ℝ (gradient U (v - w.1)) B) := by
  let K := streamOperator U g
  let gv := gradient U v
  let gw := dirichletGradient U w
  let gu := dirichletGradient U u
  have hvp : gradient U (v + w.1) = gv + gw := by
    exact map_add (gradient U) v w.1
  have hvm : gradient U (v - w.1) = gv - gw := by
    exact map_sub (gradient U) v w.1
  have hfp : gradient U (ψ + u.1) = R + gu := by
    rw [map_add, hψ]
    rfl
  have hfm : gradient U (ψ - u.1) = R - gu := by
    rw [map_sub, hψ]
    rfl
  have hp : inner ℝ gw (datumConstant U p) = 0 := by
    have h := datum_constant_sol U p gw ⟨w, rfl⟩
    exact h
  have hwzero : inner ℝ gw (gu + K R) = 0 := by
    change inner ℝ gw (gu + streamOperator U g R) = 0
    rw [hF] at hEuler
    change inner ℝ gw
      (datumConstant U p + dirichletGradient U u + streamOperator U g R) = 0 at hEuler
    simp only [inner_add_right] at hEuler
    change inner ℝ gw (datumConstant U p) + inner ℝ gw gu +
      inner ℝ gw (streamOperator U g R) = 0 at hEuler
    rw [inner_add_right]
    linarith
  have hv : inner ℝ gv (R + K gu) = inner ℝ gv B := by
    have hz : inner ℝ gv (J - datumConstant U q) = 0 := by
      exact hJ gv ⟨v, rfl⟩
    have hvec : R + K gu = (J - datumConstant U q) + B := by
      change R + streamOperator U g (dirichletGradient U u) =
        (J - datumConstant U q) + B
      rw [hR, hF, hB, map_add]
      abel
    rw [hvec, inner_add_right, hz, zero_add]
  calc
    (1 / 2 : ℝ) *
        (inner ℝ (gradient U (v + w.1))
          (gradient U (ψ + u.1) + streamOperator U g (gradient U (ψ + u.1))) +
         inner ℝ (gradient U (v - w.1))
          (gradient U (ψ - u.1) - streamOperator U g (gradient U (ψ - u.1)))) =
        inner ℝ gv (R + K gu) + inner ℝ gw (gu + K R) := by
      rw [hvp, hvm, hfp, hfm]
      change (1 / 2 : ℝ) *
        (inner ℝ (gv + gw) ((R + gu) + K (R + gu)) +
         inner ℝ (gv - gw) ((R - gu) - K (R - gu))) = _
      simp only [map_add, map_sub, inner_add_left, inner_sub_left,
        inner_add_right, inner_sub_right]
      ring
    _ = inner ℝ gv B := by rw [hv, hwzero]; ring
    _ = (1 / 2 : ℝ) *
        (inner ℝ (gradient U (v + w.1)) B +
         inner ℝ (gradient U (v - w.1)) B) := by
      rw [hvp, hvm, inner_add_left, inner_sub_left]
      ring


/-- The literal boundary-compatible pair form of `(qjoin)` for the actual
minimizing cell fields at coefficient one.  The plus field is `ψ+u`, the minus
field is `ψ-u`, and the forcing is `B=q-K_gp`. -/
theorem qjoin_at_one (U : Rect) (g : Face U → ℝ) (P : Datum2)
    (vplus vminus : Vertex U → ℝ)
    (hvb : BoundaryAgree U vminus vplus) :
    ∃ ψ : Vertex U → ℝ,
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      (1 / 2 : ℝ) *
          (inner ℝ (gradient U vplus)
            (gradient U (ψ + (localPotential U 1 one_pos g P).1) +
              streamOperator U g
                (gradient U (ψ + (localPotential U 1 one_pos g P).1))) +
           inner ℝ (gradient U vminus)
            (gradient U (ψ - (localPotential U 1 one_pos g P).1) -
              streamOperator U g
                (gradient U (ψ - (localPotential U 1 one_pos g P).1)))) =
        (1 / 2 : ℝ) *
          (inner ℝ (gradient U vplus)
            (datumConstant U (WithLp.snd P) -
              streamOperator U g (datumConstant U (WithLp.fst P))) +
           inner ℝ (gradient U vminus)
            (datumConstant U (WithLp.snd P) -
              streamOperator U g (datumConstant U (WithLp.fst P)))) := by
  obtain ⟨ψ, hψ⟩ := exists_gradient_localResidual_at_one U g P
  refine ⟨ψ, hψ, ?_⟩
  let v : Vertex U → ℝ := fun x => (vplus x + vminus x) / 2
  let w : dirichlet U := ⟨fun x => (vplus x - vminus x) / 2, by
    intro x hx
    dsimp
    rw [hvb x hx]
    ring⟩
  have hvp : v + w.1 = vplus := by
    funext x
    dsimp [v, w]
    ring
  have hvm : v - w.1 = vminus := by
    funext x
    dsimp [v, w]
    ring
  have hF := gradient_localPotential U 1 one_pos g P
  have hR : FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P) =
      localFlux U 1 one_pos g P - streamOperator U g
        (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) := by
    simp only [FiniteCell.residual, inv_one, one_smul, localFlux]
  have hE := localEuler_potential_at_one U g P w
  have hJ := localFlux_sub_datum_mem_solZero_at_one U g P
  have h := qjoin_vw_at_one U g (WithLp.fst P) (WithLp.snd P)
    (WithLp.fst (localPrimalMinimizer U 1 one_pos g P))
    (localFlux U 1 one_pos g P)
    (FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P))
    (datumConstant U (WithLp.snd P) -
      streamOperator U g (datumConstant U (WithLp.fst P)))
    (localPotential U 1 one_pos g P) w v ψ hF hR rfl hψ hE hJ
  simpa only [hvp, hvm] using h


/-- One centred residual potential works for every boundary-compatible test.
This quantifier order is needed when the test is a function of that potential. -/
theorem qjoin_at_one_centered_forall_tests (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ vplus vminus : Vertex U → ℝ, BoundaryAgree U vminus vplus →
      (1 / 2 : ℝ) *
          (inner ℝ (gradient U vplus)
            (gradient U (ψ + (localPotential U 1 one_pos g P).1) +
              streamOperator U g
                (gradient U (ψ + (localPotential U 1 one_pos g P).1))) +
           inner ℝ (gradient U vminus)
            (gradient U (ψ - (localPotential U 1 one_pos g P).1) -
              streamOperator U g
                (gradient U (ψ - (localPotential U 1 one_pos g P).1)))) =
        (1 / 2 : ℝ) *
          (inner ℝ (gradient U vplus)
            (datumConstant U (WithLp.snd P) -
              streamOperator U g (datumConstant U (WithLp.fst P))) +
           inner ℝ (gradient U vminus)
            (datumConstant U (WithLp.snd P) -
              streamOperator U g (datumConstant U (WithLp.fst P)))) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_gradient_localResidual_at_one U g P
  let ψ : Vertex U → ℝ := fun x => ψ₀ x - vertexMean U ψ₀
  have hψ : gradient U ψ =
      FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) := by
    rw [← hψ₀]
    funext e
    cases e with
    | inl e =>
      simp only [gradient_h, ψ]
      ring
    | inr e =>
      simp only [gradient_v, ψ]
      ring
  have hmean : vertexMean U ψ = 0 := by
    unfold vertexMean vertexInner
    simp only [ψ, mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      total_vertexWeight]
    have he : (area U)⁻¹ * (area U * vertexMean U ψ₀) = vertexMean U ψ₀ := by
      rw [← mul_assoc, inv_mul_cancel₀ (area_ne_zero U), one_mul]
    rw [mul_sub, he]
    change vertexMean U ψ₀ - vertexMean U ψ₀ = 0
    exact sub_self _
  refine ⟨ψ, hmean, hψ, ?_⟩
  intro vplus vminus hvb
  let v : Vertex U → ℝ := fun x => (vplus x + vminus x) / 2
  let w : dirichlet U := ⟨fun x => (vplus x - vminus x) / 2, by
    intro x hx
    dsimp
    rw [hvb x hx]
    ring⟩
  have hvp : v + w.1 = vplus := by
    funext x
    dsimp [v, w]
    ring
  have hvm : v - w.1 = vminus := by
    funext x
    dsimp [v, w]
    ring
  have hF := gradient_localPotential U 1 one_pos g P
  have hR : FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P) =
      localFlux U 1 one_pos g P - streamOperator U g
        (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) := by
    simp only [FiniteCell.residual, inv_one, one_smul, localFlux]
  have hE := localEuler_potential_at_one U g P w
  have hJ := localFlux_sub_datum_mem_solZero_at_one U g P
  have h := qjoin_vw_at_one U g (WithLp.fst P) (WithLp.snd P)
    (WithLp.fst (localPrimalMinimizer U 1 one_pos g P))
    (localFlux U 1 one_pos g P)
    (FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P))
    (datumConstant U (WithLp.snd P) -
      streamOperator U g (datumConstant U (WithLp.fst P)))
    (localPotential U 1 one_pos g P) w v ψ hF hR rfl hψ hE hJ
  simpa only [hvp, hvm] using h
end

end SquareIce.CellGrid.Rect
