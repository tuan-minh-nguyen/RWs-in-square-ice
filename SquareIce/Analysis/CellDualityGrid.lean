import SquareIce.Analysis.FiniteCellDuality
import SquareIce.Analysis.CellGrid

/-!
# Instantiation of finite-cell duality on the actual rectangular grid

This is the dependency bridge between the standalone `FiniteCellDuality`
module and `SquareIce.CellGrid` from direction (1).  All hypotheses in the
abstract finite-dimensional interface are discharged here by the concrete
weighted rectangular grid.
-/

namespace SquareIce
namespace FiniteCell
namespace Grid

noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open SquareIce.CellGrid

variable (U : CellGrid.Rect)

/-- Constants on the actual positive-bond grid, using an `L²` two-vector datum. -/
def datumConstant : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Rect.EdgeField U where
  toFun d := Rect.constantField U d.ofLp
  map_add' d d' := by
    funext e
    cases e <;> rfl
  map_smul' a d := by
    funext e
    cases e <;> rfl

/-- Componentwise normalized edge means, with an `L²` two-vector codomain. -/
def datumMean : Rect.EdgeField U →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun F := WithLp.toLp 2 (Rect.edgeMean U F)
  map_add' F G := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;>
      simp only [Rect.edgeMean, Rect.edgeField_add_apply, mul_add,
        Finset.sum_add_distrib, PiLp.add_apply]
  map_smul' a F := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;>
      simp only [Rect.edgeMean, Rect.edgeField_smul_apply, ← mul_assoc,
        Finset.mul_sum, PiLp.smul_apply, RingHom.id_apply]
    · change _ = a * (∑ e : Rect.HEdge U,
        (Rect.area U)⁻¹ * Rect.coordWeight U.n e.2 * F (Sum.inl e))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ac_rfl
    · change _ = a * (∑ e : Rect.VEdge U,
        (Rect.area U)⁻¹ * Rect.coordWeight U.m e.1 * F (Sum.inr e))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ac_rfl

lemma datum_mean_constant (d : EuclideanSpace ℝ (Fin 2)) :
    datumMean U (datumConstant U d) = d := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  change Rect.edgeMean U (Rect.constantField U d.ofLp) i = d.ofLp i
  rw [← Rect.inner_gradient_coordinate U (Rect.constantField U d.ofLp) i,
    Rect.gradient_coordinate, Rect.edgeInner_constantField]
  fin_cases i <;> simp [Rect.unitVector]

lemma datum_constant_inner (d : EuclideanSpace ℝ (Fin 2)) (F : Rect.EdgeField U) :
    inner ℝ (datumConstant U d) F = inner ℝ d (datumMean U F) := by
  change inner ℝ (Rect.constantField U d.ofLp) F =
    inner ℝ d (WithLp.toLp 2 (Rect.edgeMean U F))
  rw [real_inner_comm F (Rect.constantField U d.ofLp), Rect.inner_constantField_right,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp [Rect.edgeMean, mul_comm]

lemma datum_constant_pot (d : EuclideanSpace ℝ (Fin 2)) :
    datumConstant U d ∈ Rect.pot U := by
  let f : Rect.Vertex U → ℝ := fun x => d.ofLp 0 * x.1.val + d.ofLp 1 * x.2.val
  refine ⟨f, ?_⟩
  funext e
  cases e with
  | inl e =>
    change f (e.1.succ, e.2) - f (e.1.castSucc, e.2) = d.ofLp 0
    simp only [f, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  | inr e =>
    change f (e.1, e.2.succ) - f (e.1, e.2.castSucc) = d.ofLp 1
    simp only [f, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

lemma datum_mean_potZero (F : Rect.EdgeField U) (hF : F ∈ Rect.potZero U) :
    datumMean U F = 0 := by
  obtain ⟨u, rfl⟩ := hF
  apply (WithLp.ext_iff 2).mpr
  funext i
  exact Rect.edgeMean_dirichletGradient U u i

lemma datum_mean_solZero (F : Rect.EdgeField U) (hF : F ∈ Rect.solZero U) :
    datumMean U F = 0 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  exact Rect.edgeMean_solZero U F hF i

lemma datum_constant_sol (d : EuclideanSpace ℝ (Fin 2)) :
    datumConstant U d ∈ Rect.sol U := by
  intro F hF
  have hm := datum_mean_potZero U F hF
  have hi := datum_constant_inner U d F
  rw [hm] at hi
  simp only [inner_zero_right] at hi
  rw [real_inner_comm (datumConstant U d) F]
  exact hi

lemma stream_skewAdjoint (h : Rect.Face U → ℝ) :
    SkewAdjoint (Rect.streamOperator U h) := Rect.streamOperator_adjoint U h

/-- Actual rectangular-grid `celmin`. -/
theorem grid_celmin (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    IsLeast
      (primalEnergies ν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) P)
      (inner ℝ P (coarseOperator ν hν (Rect.streamOperator U h)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) P)) := by
  exact celmin ν hν (Rect.streamOperator U h) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) P

/-- Actual rectangular-grid `celfree`: every geometric interface has been
 discharged by `CellGrid` and the compatibility lemmas above. -/
theorem grid_celfree (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    IsLeast
      (freeEnergies ν (Rect.streamOperator U h) (datumMean U) (Rect.pot U)
        (Rect.sol U) P)
      (inner ℝ P (dualCoarseOperator ν hν (Rect.streamOperator U h)
        (datumConstant U) (datumMean U) (Rect.potZero U) (Rect.solZero U)
        (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U) P)) := by
  exact celfree ν hν (Rect.streamOperator U h) (stream_skewAdjoint U h)
    (datumConstant U) (datumMean U) (Rect.pot U) (Rect.potZero U)
    (datum_constant_inner U) (datum_mean_constant U) (datum_constant_pot U)
    (datum_constant_sol U) (datum_mean_potZero U) (datum_mean_solZero U) P

/-- Actual rectangular-grid matrix order `A_* ≤ A`. -/
theorem grid_dualCoarse_le_coarse (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    inner ℝ P (dualCoarseOperator ν hν (Rect.streamOperator U h)
      (datumConstant U) (datumMean U) (Rect.potZero U) (Rect.solZero U)
      (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U) P) ≤
    inner ℝ P (coarseOperator ν hν (Rect.streamOperator U h)
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) P) := by
  exact dualCoarse_le_coarse ν hν (Rect.streamOperator U h) (stream_skewAdjoint U h)
    (datumConstant U) (datumMean U) (Rect.pot U) (Rect.potZero U)
    (Rect.potZero_le_pot U) (datum_constant_inner U) (datum_mean_constant U)
    (datum_constant_pot U) (datum_constant_sol U) (datum_mean_potZero U)
    (datum_mean_solZero U) P

/-- Literal Dirichlet-test form of the constraint in `celj`. -/
lemma mem_adjointHarmonic_dirichlet_iff (ν : ℝ) (K : Rect.EdgeField U →ₗ[ℝ] Rect.EdgeField U)
    (w : Rect.EdgeField U) :
    w ∈ adjointHarmonic ν K (Rect.pot U) (Rect.potZero U) ↔
      w ∈ Rect.pot U ∧ ∀ u : Rect.dirichlet U,
        inner ℝ (Rect.dirichletGradient U u) (adjointFlux ν K w) = 0 := by
  constructor
  · rintro ⟨hw, hsol⟩
    refine ⟨hw, fun u => hsol (Rect.dirichletGradient U u) ⟨u, rfl⟩⟩
  · rintro ⟨hw, htest⟩
    refine ⟨hw, ?_⟩
    intro F hF
    obtain ⟨u, rfl⟩ := hF
    exact htest u

/-- Actual rectangular-grid `celj`: the runtime adjoint-harmonic quadratic
has the exact cell-energy value. -/
theorem grid_celj (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    IsGreatest
      (Set.range (fun w : adjointHarmonic ν (Rect.streamOperator U h)
        (Rect.pot U) (Rect.potZero U) =>
          dualRuntimeObjective ν (Rect.streamOperator U h) (datumMean U) P (w : _)))
      ((inner ℝ P (coarseOperator ν hν (Rect.streamOperator U h)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) P)) / 2 -
          inner ℝ (WithLp.fst P) (WithLp.snd P)) := by
  exact celj ν hν (Rect.streamOperator U h) (stream_skewAdjoint U h)
    (datumConstant U) (datumMean U) (Rect.pot U) (Rect.potZero U)
    (Rect.potZero_le_pot U) (datum_constant_inner U) (datum_mean_constant U)
    (datum_constant_pot U) (datum_constant_sol U) P

end
end Grid
end FiniteCell
end SquareIce
