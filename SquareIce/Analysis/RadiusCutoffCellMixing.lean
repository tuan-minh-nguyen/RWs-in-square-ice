import SquareIce.Components.RadiusCutoffCellLocality
import SquareIce.Probability.LocalMixing
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Spatial covariance of radius-cutoff cell observables -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

noncomputable section

/-- An observable of the cutoff cell is measurable from the phase and
the arrows in any region containing its observation box. -/
theorem measurable_cellData_comp_of_box_subset {I : Set ℝ} {K : ℕ}
    (hI : I ⊆ Iic ((K : ℝ) + 1)) (U : SquareIce.CellGrid.Rect) (z : Lattice)
    {V : Set Lattice} (hV : ↑(colorCube z (max U.m U.n + K + 3)) ⊆ V)
    (F : (Face U → ℝ) → ℝ) :
    Measurable[MeasurableSpace.comap (phaseArrowObservation V) inferInstance]
      (fun a => F ((cellData I K hI U z).toFun a)) := by
  let s := colorCube z (max U.m U.n + K + 3)
  let J := {j : Axis × Lattice // j.2 ∈ s}
  let e (j : J) : Axis × ↥s := (j.1.1, ⟨j.1.2, j.2⟩)
  let _ : Finite J := Finite.of_injective e (by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : Axis × ↥s => x.1) h)
      (congrArg (fun x : Axis × ↥s => x.2.val) h))
  let X (a : Ω) := F ((cellData I K hI U z).toFun a)
  have hX : X.FactorsThrough (phaseArrowObservation (↑s : Set Lattice)) := by
    intro a b hab
    have hσ : a.2 = b.2 := congrArg Prod.fst hab
    have hbox : BoxArrowAgreement (max U.m U.n + K + 3)
        (translate z a.1) (translate z b.1) := by
      intro x hx hy
      have hxz : x + z ∈ s := by
        apply mem_colorCube.mpr
        simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
        exact ⟨hx, hy⟩
      have hobs (i : Axis) : arrow i a.1 (x + z) = arrow i b.1 (x + z) :=
        congrArg (fun o => o.2 ⟨(i, x + z), hxz⟩) hab
      exact ⟨by simpa only [← arrow_translate, arrow_zero] using hobs 0,
        by simpa only [← arrow_translate, arrow_one] using hobs 1⟩
    change F ((cellData I K hI U z).toFun (a.1, a.2)) =
      F ((cellData I K hI U z).toFun (b.1, b.2))
    rw [← hσ, cellData_eq_of_boxArrowAgreement hI U z a.2 hbox]
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff X).mp hX
  let project (a : Phase × (↥{j : Axis × Lattice | j.2 ∈ V} → ℤ)) :
      Phase × (J → ℤ) := (a.1, fun j => a.2 ⟨j.1, hV j.2⟩)
  have hp : Measurable project :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
      (measurable_pi_apply (⟨j.1, hV j.2⟩ : {i : Axis × Lattice // i.2 ∈ V})).comp
        measurable_snd)
  have hobs : phaseArrowObservation (↑s : Set Lattice) =
      project ∘ phaseArrowObservation V := rfl
  change Measurable[MeasurableSpace.comap (phaseArrowObservation V) inferInstance] X
  rw [hg, hobs]
  have hgm : Measurable (show Phase × (J → ℤ) → ℝ from g) := measurable_of_countable _
  exact hgm.comp (hp.comp (comap_measurable _))

private theorem phase_of_ae_snd (D : StationaryModel) {p : Phase → Prop}
    (h : ∀ᵐ a ∂law D, p a.2) (σ : Phase) : p σ := by
  have hs : ∀ᵐ ω ∂D.π, ∀ᵐ τ ∂phaseLaw, p τ := Measure.ae_ae_of_ae_prod h
  have hτ : ∀ᵐ τ ∂phaseLaw, p τ := hs.exists.choose_spec
  rw [ae_iff_of_countable] at hτ
  apply hτ σ
  rw [UnpinnedDKKLM.phaseLaw_singleton]
  norm_num

/-- The spatial mixing theorem gives the covariance of the actual cutoff
cell observables at each fixed phase. The outer cell's observation box is
contained in the exterior region of the inner cell. -/
theorem exists_abs_covariance_cellData_le (D : StationaryModel) (hM : ConditionalLocalMixing D) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1)),
      ∀ (U : SquareIce.CellGrid.Rect) (z w : Lattice) (t : ℕ) (σ : Phase),
      let L := max U.m U.n + K + 3
      2 * L ≤ t →
      (↑(colorCube w L) : Set Lattice) ⊆ outsideColorCube z t →
      ∀ (F G : (Face U → ℝ) → ℝ),
      let f (ω : Environment) := F ((cellData I K hI U z).toFun (ω, σ))
      let g (ω : Environment) := G ((cellData I K hI U w).toFun (ω, σ))
      |(∫ ω, f ω * g ω ∂D.π) - (∫ ω, f ω ∂D.π) * (∫ ω, g ω ∂D.π)| ≤
        C * (∫ ω, f ω ^ 4 ∂D.π) ^ (1 / 4 : ℝ) *
          (∫ ω, g ω ^ 4 ∂D.π) ^ (1 / 4 : ℝ) * ((L : ℝ) / t) ^ α := by
  obtain ⟨β, hβ, h⟩ := hM
  obtain ⟨C, hC, hcov⟩ := h 4 (by norm_num)
  refine ⟨β / 2, C, half_pos hβ, hC, ?_⟩
  intro I K hI U z w t σ L ht hbox F G f g
  let Fz := cellData I K hI U z
  let Gw := cellData I K hI U w
  let X : Ω → ℝ := fun a => F (Fz.toFun a)
  let Y : Ω → ℝ := fun a => G (Gw.toFun a)
  have hX : MemLp X 4 (law D) := Fz.memLp_comp 4 F
  have hY : MemLp Y 4 (law D) := Gw.memLp_comp 4 G
  have hxObs := measurable_cellData_comp_of_box_subset hI U z
    (V := (↑(colorCube z L) : Set Lattice)) (subset_refl _) F
  have hyObs := measurable_cellData_comp_of_box_subset hI U w hbox G
  have hXY : Integrable (X * Y) (law D) := by
    have hx := hX.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hy := hY.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    exact hx.integrable_mul hy
  have hXp : Integrable (fun a => |X a| ^ (4 : ℝ)) (law D) := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      Fz.integrable_comp (μ := law D) (fun v => |F v| ^ (4 : ℕ))
  have hYp : Integrable (fun a => |Y a| ^ (4 : ℝ)) (law D) := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      Gw.integrable_comp (μ := law D) (fun v => |G v| ^ (4 : ℕ))
  have hb := hcov z (L : ℝ) (t : ℝ) (by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega))
    (by exact_mod_cast ht) X Y
    (by rw [Nat.floor_natCast]; exact hxObs) (by rw [Nat.floor_natCast]; exact hyObs)
    (by simpa only [ENNReal.ofReal_ofNat] using hX)
    (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have habs (x : ℝ) : |x| ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← abs_pow, abs_of_nonneg (by positivity)]
  apply phase_of_ae_snd D (p := fun τ =>
    |(∫ ω, X (ω, τ) * Y (ω, τ) ∂D.π) - (∫ ω, X (ω, τ) ∂D.π) *
      (∫ ω, Y (ω, τ) ∂D.π)| ≤ C * (∫ ω, X (ω, τ) ^ 4 ∂D.π) ^ (1 / 4 : ℝ) *
      (∫ ω, Y (ω, τ) ^ 4 ∂D.π) ^ (1 / 4 : ℝ) * ((L : ℝ) / t) ^ (β / 2)) _ σ
  filter_upwards [hb, condExp_phase_eq D hXY, condExp_phase_eq D (hX.integrable (by norm_num)),
    condExp_phase_eq D (hY.integrable (by norm_num)), condExp_phase_eq D hXp,
    condExp_phase_eq D hYp] with a hab hxy hx hy hxp hyp
  rw [hxy, hx, hy, hxp, hyp] at hab
  simpa only [Pi.mul_apply, habs, show β * (1 - 2 / 4) = β / 2 by ring] using hab

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
