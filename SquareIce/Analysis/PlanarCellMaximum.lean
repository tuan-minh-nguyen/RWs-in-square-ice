import SquareIce.Analysis.Occupation.CellAdjacent
import SquareIce.Analysis.JoinedCell.CanonicalResidual

/-! # Lemma 6.11. Maximum estimate for the two cell potentials -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.FiniteCell.Grid

namespace SquareIce.FiniteCell.ShortInterval

private theorem exists_vertex_maximum {U : Rect} (f : Vertex U → ℝ) :
    ∃ x : Vertex U, ‖f‖ ≤ |f x| := by
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image (fun y => |f y|) Finset.univ_nonempty
  refine ⟨x, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun y => ?_⟩
  simpa only [Real.norm_eq_abs] using hx y (Finset.mem_univ y)

/-- We take the two maxima separately. The residual potential is the
mean-zero representative used in the local density identities. -/
theorem cell_maximum_of_adjacent (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ)
    (hg : ∀ v w : Face U, (v.1 = w.1 ∧ v.2.val + 1 = w.2.val) ∨
      (v.2 = w.2 ∧ v.1.val + 1 = w.1.val) → |g w - g v| ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 2) :
    let P := pair p (s • p)
    let u := (localPotential U 1 one_pos g P).1
    let ψ := canonicalCellResidual U g P
    ‖u‖ + ‖ψ‖ ≤ (2 : ℝ) ^ 12 * ((U.m : ℝ) * (s + cellHeightMaximum U g) +
      Real.sqrt (vertexInner U u u) + Real.sqrt (vertexInner U ψ ψ)) := by
  intro P u ψ
  have hs₀ := zero_le_one.trans hs
  have hp' (j : Fin 2) : |(WithLp.fst P).ofLp j| ≤ 2 := by
    simpa only [P, withLp_fst_pair, Real.norm_eq_abs] using (PiLp.norm_apply_le p j).trans hp
  have hq' (j : Fin 2) : |(WithLp.snd P).ofLp j| ≤ 2 * s := by
    change |s * p j| ≤ _
    rw [abs_mul, abs_of_nonneg hs₀, mul_comm]
    exact mul_le_mul_of_nonneg_right (hp' j) hs₀
  obtain ⟨v, hm, hgrad, hmax⟩ := exists_centered_cellMaximum_of_adjacent_faces U hU g P hg
    (cellHeightMaximum_nonneg U g) (by norm_num : (0 : ℝ) ≤ 2) (show 0 ≤ 2 * s by positivity)
    (abs_le_cellHeightMaximum U g) hp' hq'
  rw [canonicalCellResidual_eq U hU g P v hm hgrad] at hmax
  obtain ⟨x, hx⟩ := exists_vertex_maximum u
  obtain ⟨y, hy⟩ := exists_vertex_maximum ψ
  refine ((add_le_add hx hy).trans (hmax x y)).trans ?_
  change (2 : ℝ) ^ 10 * ((U.m : ℝ) * (2 * s + 2 * cellHeightMaximum U g * 2) +
    Real.sqrt (vertexInner U u u) + Real.sqrt (vertexInner U ψ ψ)) ≤ _
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.m) hs₀,
    Real.sqrt_nonneg (vertexInner U u u), Real.sqrt_nonneg (vertexInner U ψ ψ)]

/-- Lemma 6.11 for the actual planar radius cutoff on a translated square.
Outside a single null set the estimate holds for every admissible datum. -/
theorem ae_planar_cell_maximum
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (U : Rect) (hU : U.m = U.n) (z : Lattice) {R : ℝ} {M : ℕ}
    (hR : R - 2 ≤ (M : ℝ) + 1) :
    ∀ᵐ b ∂law D, ∀ {s : ℝ}, 1 ≤ s → ∀ {p : EuclideanSpace ℝ (Fin 2)}, ‖p‖ ≤ 2 →
      let g := (cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr hR) U z).toFun b
      let P := pair p (s • p)
      let u := (localPotential U 1 one_pos g P).1
      let ψ := canonicalCellResidual U g P
      ‖u‖ + ‖ψ‖ ≤ (2 : ℝ) ^ 12 * ((U.m : ℝ) * (s + cellHeightMaximum U g) +
        Real.sqrt (vertexInner U u u) + Real.sqrt (vertexInner U ψ ψ)) := by
  filter_upwards [ae_planar_cell_adjacent S U z hR] with b hb
  intro s hs p hp
  exact cell_maximum_of_adjacent U hU _ hb hs hp

end SquareIce.FiniteCell.ShortInterval
