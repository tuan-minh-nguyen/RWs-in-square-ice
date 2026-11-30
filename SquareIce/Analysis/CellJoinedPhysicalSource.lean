import SquareIce.Analysis.CellJoinedStreamGenerator

set_option warningAsError true

/-!
# Physical source equation on the joined graph

The actual minimizing cell fields at symmetric coefficient one determine
one centred residual potential. Its plus and minus combinations with the
Dirichlet potential define a single function on the joined graph.

We identify every joined test with the two compatible cell tests. The
source on each copy is the same field q - K_g p. This establishes the
source identity at all natural shifted powers, with the actual edge
weights and the signed nonzero-stream generator. The geometric rate
bound and the uniform estimate of the physical source remain separate.

Source: paper/main.tex, Lemma lem:cell.maximum, equation qjoin.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.CellMoserConvex

noncomputable section

/-- The source on each of the two copies of the cell. -/
def joinedPhysicalSource (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    Bool × Edge U → ℝ := fun z =>
  (datumConstant U (WithLp.snd P) -
    streamOperator U g (datumConstant U (WithLp.fst P))) z.2

/-- The compatible pair of physical potentials. -/
def joinedPhysicalPotential (U : Rect) (g : Face U → ℝ) (P : Datum2)
    (ψ : Vertex U → ℝ) : JoinedVertex U → ℝ :=
  pairToJoined U (ψ - (localPotential U 1 one_pos g P).1)
    (ψ + (localPotential U 1 one_pos g P).1)

private lemma physicalPotential_boundaryAgree (U : Rect) (g : Face U → ℝ)
    (P : Datum2) (ψ : Vertex U → ℝ) :
    BoundaryAgree U (ψ - (localPotential U 1 one_pos g P).1)
      (ψ + (localPotential U 1 one_pos g P).1) := by
  intro x hx
  change ψ x - (localPotential U 1 one_pos g P).1 x =
    ψ x + (localPotential U 1 one_pos g P).1 x
  rw [(localPotential U 1 one_pos g P).2 x hx]
  ring

/-- The exact pairing of an arbitrary joined test with the common physical
bond source equals the two cell pairings multiplied by the cell area. -/
theorem joinedPhysicalSource_pairing (U : Rect) (g : Face U → ℝ)
    (P : Datum2) (v : JoinedVertex U → ℝ) :
    (∑ z : Bool × Edge U, edgeWeight U z.2 *
      (v (copyVertex U z.1 (rightEndpoint U z.2)) -
        v (copyVertex U z.1 (leftEndpoint U z.2))) *
      joinedPhysicalSource U g P z) =
      area U *
        (inner ℝ (gradient U (fun x => v (copyVertex U true x)))
          (datumConstant U (WithLp.snd P) -
            streamOperator U g (datumConstant U (WithLp.fst P))) +
         inner ℝ (gradient U (fun x => v (copyVertex U false x)))
          (datumConstant U (WithLp.snd P) -
            streamOperator U g (datumConstant U (WithLp.fst P)))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [inner_eq_edgeInner]
  unfold edgeInner
  have hn (a b : ℝ) : area U * ((area U)⁻¹ * a + (area U)⁻¹ * b) = a + b := by
    field_simp [area_ne_zero U]
  rw [hn]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    rw [gradient_eq_endpoints]
    simp only [joinedPhysicalSource]
  · apply Finset.sum_congr rfl
    intro e _
    rw [gradient_eq_endpoints]
    rfl

/-- There is one centred physical potential satisfying the joined source
equation for every test, not a separate choice for each exponent. -/
theorem exists_centered_joinedPhysicalSource (U : Rect) (g : Face U → ℝ)
    (P : Datum2) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ v : JoinedVertex U → ℝ,
        -(∑ x, joinedWeight U x * v x *
          generatorIncrement (joinedStreamGenerator U g)
            (joinedPhysicalPotential U g P ψ) x) =
        ∑ z : Bool × Edge U, edgeWeight U z.2 *
          (v (copyVertex U z.1 (rightEndpoint U z.2)) -
            v (copyVertex U z.1 (leftEndpoint U z.2))) *
          joinedPhysicalSource U g P z := by
  obtain ⟨ψ, hmean, hgrad, htest⟩ :=
    qjoin_at_one_centered_forall_tests U g P
  refine ⟨ψ, hmean, hgrad, ?_⟩
  intro v
  let vp : Vertex U → ℝ := fun x => v (copyVertex U true x)
  let vm : Vertex U → ℝ := fun x => v (copyVertex U false x)
  have hB : BoundaryAgree U vm vp := by
    intro x hx
    simp [vm, vp, copyVertex, hx]
  have h := htest vp vm hB
  rw [joinedStreamGenerator_pairing_eq, joinedPhysicalSource_pairing]
  have hplus : (fun x => joinedPhysicalPotential U g P ψ (copyVertex U true x)) =
      ψ + (localPotential U 1 one_pos g P).1 := by
    funext x
    exact pairToJoined_copy_true U (physicalPotential_boundaryAgree U g P ψ) x
  have hminus : (fun x => joinedPhysicalPotential U g P ψ (copyVertex U false x)) =
      ψ - (localPotential U 1 one_pos g P).1 := by
    funext x
    rfl
  rw [hplus, hminus]
  simp only [inner_add_right, inner_sub_right] at h
  rw [streamOperator_inner, streamOperator_inner] at h
  simp only [inner_eq_edgeInner] at h
  change area U *
      (edgeInner U (gradient U vp)
          (gradient U (ψ + (localPotential U 1 one_pos g P).1)) +
        streamForm U g (gradient U vp)
          (gradient U (ψ + (localPotential U 1 one_pos g P).1)) +
        (edgeInner U (gradient U vm)
          (gradient U (ψ - (localPotential U 1 one_pos g P).1)) -
        streamForm U g (gradient U vm)
          (gradient U (ψ - (localPotential U 1 one_pos g P).1)))) = _
  simp only [inner_eq_edgeInner]
  have he := congrArg (fun a : ℝ => 2 * area U * a) h
  nlinarith only [he]

/-- The nonlinear source tests used in the Moser iteration are all available
for the same physical potential and bond source. -/
theorem exists_centered_joinedPhysicalSource_all_powers
    (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    ∃ ψ : Vertex U → ℝ, vertexMean U ψ = 0 ∧
      gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) ∧
      ∀ (n : ℕ) (b : ℝ),
        -(∑ x, joinedWeight U x *
          phiDeriv n b (joinedPhysicalPotential U g P ψ x) *
          generatorIncrement (joinedStreamGenerator U g)
            (joinedPhysicalPotential U g P ψ) x) =
        bondDerivativeSource U n b (joinedPhysicalPotential U g P ψ)
          (joinedPhysicalSource U g P) := by
  obtain ⟨ψ, hm, hg, h⟩ := exists_centered_joinedPhysicalSource U g P
  refine ⟨ψ, hm, hg, ?_⟩
  intro n b
  exact h (fun x => phiDeriv n b (joinedPhysicalPotential U g P ψ x))

end

end SquareIce.CellGrid.Rect
