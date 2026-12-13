import SquareIce.Analysis.Occupation.LocalExtension

/-! # Boundedness, measurability and positivity of the local observables -/

set_option autoImplicit false

open MeasureTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.ComponentBandBridge.CumulativeFairResidual

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

private theorem bounded_observable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (Y : FiniteRangeMap α β) (f : β → ℝ) :
    Measurable (fun a => f (Y.toFun a)) ∧ ∃ K : ℝ, ∀ a, |f (Y.toFun a)| ≤ K := by
  exact ⟨Y.measurable_comp f, by simpa only [Real.norm_eq_abs] using Y.bound_comp f⟩

/-- At each fixed cutoff every local vertex observable, including both
densities and their base terms, is measurable and bounded. -/
theorem planar_vertex_measurable_bounded (R : ℝ) (U : Rect)
    (Φ : (Face U → ℝ) → Vertex U → ℝ) (x : Lattice) :
    Measurable (fun a => augmentedLocalVertexValue (planarAugmentedFaceField R) U Φ a x) ∧
    ∃ K : ℝ, ∀ a, |augmentedLocalVertexValue (planarAugmentedFaceField R) U Φ a x| ≤ K := by
  let G := planarAugmentedFaceField R
  let f (v : Vertex U) (a : Ω × GridOffset U) :=
    vertexIncidenceWeight U a.2 x v *
      Φ (augmentedCellFaceData G U a (x - localVertexDisplacement U v)) v
  have h (v : Vertex U) : Measurable (f v) ∧ ∃ K : ℝ, ∀ a, |f v a| ≤ K :=
    bounded_observable (augmentedJointCellDataMapOfFiniteRange G
      (planarAugmentedFaceField_finite_range R) U (x - localVertexDisplacement U v)).prodSnd
      (fun gθ => vertexIncidenceWeight U gθ.2 x v * Φ gθ.1 v)
  choose K hK using fun v => (h v).2
  exact ⟨Finset.measurable_sum _ (fun v _ => (h v).1),
    ∑ v, K v, fun a => (Finset.abs_sum_le_sum_abs (fun v => f v a) _).trans
      (Finset.sum_le_sum (fun v _ => hK v a))⟩

/-- At each fixed cutoff both stationary currents are bounded measurable
edge observables. The bound need not be uniform in the cutoff. -/
theorem planar_edge_measurable_bounded (R : ℝ) (U : Rect)
    (Φ : (Face U → ℝ) → EdgeField U) (i : Axis) (x : Lattice) :
    Measurable (fun a => augmentedLocalEdgeValue (planarAugmentedFaceField R) U Φ i a x) ∧
    ∃ K : ℝ, ∀ a, |augmentedLocalEdgeValue (planarAugmentedFaceField R) U Φ i a x| ≤ K := by
  let M (j : Axis) := (augmentedCellPairMapOfFiniteRange (planarAugmentedFaceField R)
    (planarAugmentedFaceField_finite_range R) U (x - step j) x).prodSnd
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · exact bounded_observable (M 1) (fun gθ =>
      coordWeight U.n (gridHEdge U gθ.2 x).2 * Φ gθ.1.1 (Sum.inl (gridHEdge U gθ.2 x)) +
        if localCoordinate gθ.2.2 x.2 = 0 then
          coordWeight U.n (cellTopHEdge U gθ.2 x).2 * Φ gθ.1.2 (Sum.inl (cellTopHEdge U gθ.2 x))
        else 0)
  · exact bounded_observable (M 0) (fun gθ =>
      coordWeight U.m (gridVEdge U gθ.2 x).1 * Φ gθ.1.1 (Sum.inr (gridVEdge U gθ.2 x)) +
        if localCoordinate gθ.2.1 x.1 = 0 then
          coordWeight U.m (cellRightVEdge U gθ.2 x).1 * Φ gθ.1.2 (Sum.inr (cellRightVEdge U gθ.2 x))
        else 0)

private lemma product_density_nonneg (U : Rect) (F : EdgeField U) (v : Vertex U) :
    0 ≤ cellProductDensity U F F v := by
  unfold cellProductDensity
  apply mul_nonneg (inv_nonneg.mpr (vertexWeight_pos U v).le)
  apply Finset.sum_nonneg
  intro e _
  rw [mul_assoc, ← sq]
  apply mul_nonneg _ (sq_nonneg _)
  apply mul_nonneg (edgeWeight_pos U e).le
  unfold cellEdgeAverage cellVertexIndicator
  split_ifs <;> norm_num

/-- Nonnegativity also holds on a common cell edge or corner. -/
theorem planar_densities_nonneg (R : ℝ) (U : Rect) (P : Datum2) {s : ℝ}
    (hs : 0 < s) (a : Ω × GridOffset U) (x : Lattice) :
    0 ≤ augmentedLocalVertexValue (planarAugmentedFaceField R) U
      (fun g => canonicalEnergyDensity U g P) a x ∧
    0 ≤ augmentedLocalVertexValue (planarAugmentedFaceField R) U
      (fun g => canonicalDifferenceDensity U g P s) a x := by
  constructor <;> apply Finset.sum_nonneg <;> intro v _ <;>
    apply mul_nonneg (vertexIncidenceWeight_nonneg U a.2 x v)
  · exact add_nonneg (product_density_nonneg U _ _) (product_density_nonneg U _ _)
  · exact mul_nonneg (inv_nonneg.mpr hs.le) (product_density_nonneg U _ _)

open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4

/-- Although the potential is chosen from a range, its boundary value
fixes the additive constant. We can therefore take linear combinations
before or after choosing the potential. -/
theorem cellPotential_linear (U : Rect) (g : Face U → ℝ) (P Q : Datum2) (y z : ℝ) :
    localPotential U 1 one_pos g (y • P + z • Q) =
      y • localPotential U 1 one_pos g P + z • localPotential U 1 one_pos g Q := by
  have hi : Function.Injective (dirichletGradient U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    funext x
    have hsq := dirichlet_apply_sq_le_horizontal U u x.1 x.2
    have hz : Rect.gradient U u.1 = 0 := hu
    rw [hz] at hsq
    simp at hsq
    simpa using hsq
  let M := primalMinimizerMap 1 one_pos (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
  let T : PairSpace (EdgeField U) →ₗ[ℝ] EdgeField U :=
    ⟨⟨WithLp.fst, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let B : Datum2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ⟨⟨WithLp.fst, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let L := T.comp M - (datumConstant U).comp B
  have he (Y : Datum2) : dirichletGradient U (localPotential U 1 one_pos g Y) = L Y := by
    change _ = WithLp.fst (localPrimalMinimizer U 1 one_pos g Y) - datumConstant U (WithLp.fst Y)
    rw [gradient_localPotential]
    abel
  apply hi
  rw [he, map_add, map_smul, map_smul, map_add, map_smul, map_smul, he, he]

/-- The two coordinate correctors determine the corrector in each
direction, at every vertex of the shifted tiling. -/
theorem augmentedTiledPotential_eq_sum (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedTiledPotentialValue G U 1 one_pos (pair p (s • p)) a x =
      ∑ i : Axis, p i * augmentedTiledPotentialValue G U 1 one_pos
        (pair (EuclideanSpace.single i 1) (s • EuclideanSpace.single i 1)) a x := by
  let e : Axis → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let Y := fun i => pair (e i) (s • e i)
  have hp : p = p 0 • e 0 + p 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  have he : pair p (s • p) = p 0 • Y 0 + p 1 • Y 1 := by
    apply pair_ext
    · exact hp
    · change s • p = p 0 • s • e 0 + p 1 • s • e 1
      exact (congrArg (s • ·) hp).trans (by
        rw [smul_add, smul_comm s (p 0), smul_comm s (p 1)])
  unfold augmentedTiledPotentialValue
  rw [he, cellPotential_linear, Fin.sum_univ_two]
  rfl

end
end SquareIce.FiniteCell.ShortInterval
