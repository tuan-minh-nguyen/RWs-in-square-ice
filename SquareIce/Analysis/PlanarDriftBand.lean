import SquareIce.Analysis.PlanarDriftTail

/-! # The eighth moment of a finite interval of omitted heights -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section


theorem drift_lpNorm_eighth {D : StationaryModel} {f : Ω → ℝ}
    (hf : MemLp f 8 (law D)) :
    lpNorm f 8 (law D) ^ 8 = ∫ b, f b ^ 8 ∂law D := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← Lp.norm_toLp f hf,
    SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < 8)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with b hb
  rw [hb, Real.norm_eq_abs]
  exact BandMoments.abs_pow_two_mul _ 4

def driftBand (R L : ℝ) (x : Lattice) (b : Ω) : ℝ :=
  omittedHeight R b x - omittedHeight L b x

theorem driftBand_memLp (D : StationaryModel) (R L : ℝ) (x : Lattice) :
    MemLp (driftBand R L x) 8 (law D) :=
  ((omittedHeightMap R x).pair (omittedHeightMap L x)).memLp_comp _ (fun t => t.1 - t.2)

private theorem band_eq_phase {R L : ℝ} (hRL : R ≤ L) (x : Lattice) (b : Ω) :
    let hL : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
    driftBand R L x b =
      (phaseField (Ioc R L) ⌈L⌉₊
        (by rw [preimage_add_two_Ioc]; exact fun _ h => h.2.trans hL)).toFun b.2 b.1 x := by
  intro hL
  rw [phaseField_Ioc_eq_sub_Iic hRL hL]
  have hR := Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hL)
  have he := RealRadiusCutoff.value_eq_of_bounds (Iic (R-2)) hR
    (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R] : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1))
    (x - phaseAnchor b.2) (translate (phaseAnchor b.2) b.1)
  simp only [phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual]
  unfold driftBand omittedHeight
  rw [sub_sub_sub_cancel_left]
  exact congrArg (fun v => (planarAugmentedFaceField L).toFun b x - v) he.symm

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

theorem exists_driftBand_bound {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {R L t : ℝ}, 1 ≤ R → R ≤ L → 1 ≤ t →
      (BandMoments.bandJ R L : ℝ) ≤ B * t →
      ∀ x, lpNorm (driftBand R L x) 8 (law D) ≤ C * t := by
  obtain ⟨A, hA, hband, _⟩ := exists_planarBand_and_cutoff_moment_bounds_of_source S hS 4 (by decide)
  let C := 1 + A * B ^ 4
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro R L t hR hRL ht hcount x
  have hL : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
  have hI : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((⌈L⌉₊ : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ h => h.2.trans hL
  have hm (y : Lattice) :
      (∫ ω, cylinder (Ioc R L) (RealRadiusCutoff.candidates ⌈L⌉₊ y) y ω ^ 8 ∂D.π) ≤
        A * (BandMoments.bandJ R L : ℝ) ^ 4 := by
    simpa only [BandMoments.abs_pow_two_mul] using hband R L hR hRL y
  apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) (show 0 ≤ C * t by positivity)
  rw [drift_lpNorm_eighth (driftBand_memLp D R L x), mul_pow]
  simp_rw [band_eq_phase hRL]
  refine (integral_phaseField_pow_le D (Ioc R L) ⌈L⌉₊ 8 hI hm x).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcount 4) hA.le).trans ?_
  rw [mul_pow, ← mul_assoc]
  have hc := (show A * B ^ 4 ≤ C from le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hC (by decide : 8 ≠ 0))
  exact mul_le_mul hc (pow_le_pow_right₀ ht (by decide)) (by positivity) (by positivity)


end
end SquareIce.FiniteCell.ShortInterval
