import SquareIce.Components.Locality.RadiusCutoffCellLocality
import SquareIce.RaySpinka.Coupling.LocalMixing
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

/-- A phase and the arrows in a finite box suffice to measure any observable
constant on configurations agreeing on those data. -/
theorem measurable_of_phase_box (X : Ω → ℝ) (z : Lattice) (L : ℕ)
    (hloc : ∀ ω η σ, BoxArrowAgreement L (translate z ω) (translate z η) →
      X (ω, σ) = X (η, σ))
    {V : Set Lattice} (hV : ↑(colorCube z L) ⊆ V) :
    Measurable[MeasurableSpace.comap (phaseArrowObservation V) inferInstance] X := by
  let s := colorCube z L
  let J := {j : Axis × Lattice // j.2 ∈ s}
  let e (j : J) : Axis × ↥s := (j.1.1, ⟨j.1.2, j.2⟩)
  let _ : Finite J := Finite.of_injective e (by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : Axis × ↥s => x.1) h)
      (congrArg (fun x : Axis × ↥s => x.2.val) h))
  have hX : X.FactorsThrough (phaseArrowObservation (↑s : Set Lattice)) := by
    rintro ⟨a, σ⟩ ⟨b, τ⟩ hab
    have hσ : σ = τ := congrArg Prod.fst hab
    subst τ
    apply hloc
    intro x hx hy
    have hxz : x + z ∈ s := by
      apply mem_colorCube.mpr
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
      exact ⟨hx, hy⟩
    have hobs (i : Axis) : arrow i a (x + z) = arrow i b (x + z) :=
      congrArg (fun o => o.2 ⟨(i, x + z), hxz⟩) hab
    exact ⟨by simpa only [← arrow_translate, arrow_zero] using hobs 0,
      by simpa only [← arrow_translate, arrow_one] using hobs 1⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff X).mp hX
  let project (a : Phase × (↥{j : Axis × Lattice | j.2 ∈ V} → ℤ)) :
      Phase × (J → ℤ) := (a.1, fun j => a.2 ⟨j.1, hV j.2⟩)
  have hp : Measurable project :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
      (measurable_pi_apply (⟨j.1, hV j.2⟩ : {i : Axis × Lattice // i.2 ∈ V})).comp
        measurable_snd)
  have hobs : phaseArrowObservation (↑s : Set Lattice) =
      project ∘ phaseArrowObservation V := rfl
  rw [hg, hobs]
  have hgm : Measurable (show Phase × (J → ℤ) → ℝ from g) := measurable_of_countable _
  exact hgm.comp (hp.comp (comap_measurable _))

/-- An observable of the cutoff cell is measurable from the phase and
the arrows in any region containing its observation box. -/
theorem measurable_cellData_comp_of_box_subset {I : Set ℝ} {K : ℕ}
    (hI : I ⊆ Iic ((K : ℝ) + 1)) (U : SquareIce.CellGrid.Rect) (z : Lattice)
    {V : Set Lattice} (hV : ↑(colorCube z (max U.m U.n + K + 3)) ⊆ V)
    (F : (Face U → ℝ) → ℝ) :
    Measurable[MeasurableSpace.comap (phaseArrowObservation V) inferInstance]
      (fun a => F ((cellData I K hI U z).toFun a)) := by
  refine measurable_of_phase_box _ z _ ?_ hV
  exact fun _ _ σ h => congrArg F (cellData_eq_of_boxArrowAgreement hI U z σ h)

private theorem phase_of_ae_snd (D : StationaryModel) {p : Phase → Prop}
    (h : ∀ᵐ a ∂law D, p a.2) (σ : Phase) : p σ := by
  have hs : ∀ᵐ ω ∂D.π, ∀ᵐ τ ∂phaseLaw, p τ := Measure.ae_ae_of_ae_prod h
  have hτ : ∀ᵐ τ ∂phaseLaw, p τ := hs.exists.choose_spec
  rw [ae_iff_of_countable] at hτ
  apply hτ σ
  rw [UnpinnedDKKLM.phaseLaw_singleton]
  norm_num

/-- At any fixed phase, we retain the conditional mixing estimate
with the same exponent and constant. -/
theorem exists_abs_covariance_phase_le (D : StationaryModel) (hM : ConditionalLocalMixing D)
    {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t : ℕ} (z : Lattice), 1 ≤ L → 2 * L ≤ t →
      ∀ (X Y : Ω → ℝ),
      Measurable[MeasurableSpace.comap (phaseArrowObservation (colorCube z L)) inferInstance] X →
      Measurable[MeasurableSpace.comap (phaseArrowObservation (outsideColorCube z t)) inferInstance] Y →
      MemLp X (ENNReal.ofReal q) (law D) → MemLp Y (ENNReal.ofReal q) (law D) →
      ∀ σ : Phase, |(∫ ω, X (ω, σ) * Y (ω, σ) ∂D.π) -
        (∫ ω, X (ω, σ) ∂D.π) * (∫ ω, Y (ω, σ) ∂D.π)| ≤
        C * (∫ ω, |X (ω, σ)| ^ q ∂D.π) ^ (1 / q) *
          (∫ ω, |Y (ω, σ)| ^ q ∂D.π) ^ (1 / q) * ((L : ℝ) / t) ^ (hM.choose * (1 - 2 / q)) := by
  obtain ⟨C, hC, hcov⟩ := hM.choose_spec.2 q hq
  refine ⟨C, hC, ?_⟩
  intro L t z hL ht X Y hx hy hX hY
  have hb := hcov z (L : ℝ) t (by exact_mod_cast hL) (by exact_mod_cast ht) X Y
    (by rw [Nat.floor_natCast]; exact hx) (by rw [Nat.floor_natCast]; exact hy) hX hY
  have hq₀ : 0 < q := by linarith
  have hq₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq.le
  have hq₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq₂
  have hXY : Integrable (X * Y) (law D) :=
    (hX.mono_exponent hq₂).integrable_mul (hY.mono_exponent hq₂)
  have hmoment {Z : Ω → ℝ} (hZ : MemLp Z (ENNReal.ofReal q) (law D)) :
      Integrable (fun a => |Z a| ^ q) (law D) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq₀.le] using
      hZ.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq₀).ne' ENNReal.ofReal_ne_top
  refine phase_of_ae_snd D ?_
  filter_upwards [hb, condExp_phase_eq D hXY, condExp_phase_eq D (hX.integrable hq₁),
    condExp_phase_eq D (hY.integrable hq₁), condExp_phase_eq D (hmoment hX),
    condExp_phase_eq D (hmoment hY)] with a hab hxy hx' hy' hxp hyp
  rw [hxy, hx', hy', hxp, hyp] at hab
  exact hab

/-- We estimate the covariance of the actual cutoff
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
  obtain ⟨C, hC, hcov⟩ := exists_abs_covariance_phase_le D hM (q := 4) (by norm_num)
  refine ⟨hM.choose / 2, C, half_pos hM.choose_spec.1, hC, ?_⟩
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
  have hb := hcov z (show 1 ≤ L by dsimp [L]; omega) ht X Y hxObs hyObs
    (by simpa only [ENNReal.ofReal_ofNat] using hX)
    (by simpa only [ENNReal.ofReal_ofNat] using hY) σ
  have habs (x : ℝ) : |x| ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← abs_pow, abs_of_nonneg (by positivity)]
  simpa only [habs, show hM.choose * (1 - 2 / 4) = hM.choose / 2 by ring] using hb

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
