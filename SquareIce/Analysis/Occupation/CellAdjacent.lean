import SquareIce.Components.Radius.RadiusCutoffCellData
import SquareIce.Components.Radius.RealPlanarRadiusMasking

/-! # Adjacent face differences for the planar cutoff on a rectangle -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.RealRadiusCutoff (cellData)

namespace SquareIce.FiniteCell.ShortInterval

/-- Every edge between two faces of a translated rectangle has its original
height difference or zero, according to the radius of the component at its
odd endpoint. In particular the absolute difference is at most one. -/
theorem planar_cell_adjacent_of_finite (b : PhaseAugmented.Ω)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor b.2) b.1))
    (U : Rect) (z : Lattice) {R : ℝ} {M : ℕ} (hR : R - 2 ≤ (M : ℝ) + 1) :
    let g := (cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr hR) U z).toFun b
    ∀ v w : Face U, (v.1 = w.1 ∧ v.2.val + 1 = w.2.val) ∨
      (v.2 = w.2 ∧ v.1.val + 1 = w.1.val) → |g w - g v| ≤ 1 := by
  intro g v w hvw
  let x (f : Face U) : Lattice := z + ((f.1.val : ℤ), (f.2.val : ℤ))
  have hadj : Adjacent (x v) (x w) := by
    rcases hvw with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · right; right; left
      ext <;> simp only [x, Prod.fst_add, Prod.snd_add, h₁] <;> omega
    · left
      ext <;> simp only [x, Prod.fst_add, Prod.snd_add, h₂] <;> omega
  obtain ⟨r, hr⟩ := exists_phaseField_increment_radius b.2 b.1 hadj hf
  have h := hr (Iic R) M (by rw [preimage_add_two_Iic]; exact Iic_subset_Iic.mpr hR)
  simp only [phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual] at h
  change g w - g v = _ at h
  rw [h]
  split_ifs
  · exact_mod_cast (normalizedHeight_oneLipschitz b.1 _ _ (adjacent_symm hadj)).le
  · norm_num

/-- The adjacent face bound holds almost surely on the checkerboard phase
and arrow law, also for nonintegral cutoff radii. -/
theorem ae_planar_cell_adjacent
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (U : Rect) (z : Lattice) {R : ℝ} {M : ℕ} (hR : R - 2 ≤ (M : ℝ) + 1) :
    ∀ᵐ b ∂law D,
      let g := (cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr hR) U z).toFun b
      ∀ v w : Face U, (v.1 = w.1 ∧ v.2.val + 1 = w.2.val) ∨
        (v.2 = w.2 ∧ v.1.val + 1 = w.1.val) → |g w - g v| ≤ 1 := by
  filter_upwards [ae_forall_finiteComponentAt_phase D (ae_finiteComponentAt_of_source S)] with b hb
  exact planar_cell_adjacent_of_finite b hb U z hR

end SquareIce.FiniteCell.ShortInterval
