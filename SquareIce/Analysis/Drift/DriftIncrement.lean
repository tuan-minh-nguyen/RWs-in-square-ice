import SquareIce.Analysis.Drift.DriftBand
import SquareIce.Analysis.Drift.DriftScales

/-! # Eighth moments of increments of the omitted height -/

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


def omittedIncrement (R : ℝ) (x z : Lattice) (b : Ω) : ℝ :=
  omittedHeight R b (z + x) - omittedHeight R b x

theorem omittedIncrement_memLp (D : StationaryModel) (R : ℝ) (x z : Lattice) :
    MemLp (omittedIncrement R x z) 8 (law D) :=
  ((omittedHeightMap R (z + x)).pair (omittedHeightMap R x)).memLp_comp _ (fun t => t.1 - t.2)

private theorem omittedIncrement_translate (D : StationaryModel) (R : ℝ) (x z : Lattice) :
    lpNorm (omittedIncrement R x z) 8 (law D) = lpNorm (omittedIncrement R 0 z) 8 (law D) := by
  have he : omittedIncrement R x z = omittedIncrement R 0 z ∘ augTranslate x := by
    funext b
    simp only [omittedIncrement, Function.comp_apply, add_zero, omittedHeight_translate, zero_add,
      sub_sub_sub_cancel_right]
  rw [← toReal_eLpNorm (omittedIncrement_memLp D R x z).aestronglyMeasurable,
    ← toReal_eLpNorm (omittedIncrement_memLp D R 0 z).aestronglyMeasurable, he,
    eLpNorm_comp_measurePreserving (omittedIncrement_memLp D R 0 z).aestronglyMeasurable
      (measurePreserving_augTranslate D x)]

private theorem step_face (k : ℕ) (i : Axis) {r : ℕ} (hr : 0 < r) (hk : k < r) :
    ∃ f : Face (smallSquare r hr), driftFacePoint f = k • step i := by
  fin_cases i
  · exact ⟨(⟨k, hk⟩, ⟨0, hr⟩), by simp [driftFacePoint, step]⟩
  · exact ⟨(⟨0, hr⟩, ⟨k, hk⟩), by simp [driftFacePoint, step]⟩

private theorem increment_lpNorm_le {U : Rect} (f : Face U) (D : StationaryModel)
    (R L : ℝ) :
    lpNorm (omittedIncrement R 0 (driftFacePoint f)) 8 (law D) ≤
      lpNorm (omittedCellMap L U).toFun 8 (law D) +
      (lpNorm (driftBand R L (driftFacePoint f)) 8 (law D) +
        lpNorm (driftBand R L 0) 8 (law D)) := by
  let z := driftFacePoint f
  have he : omittedIncrement R 0 z =
      omittedIncrement L 0 z + (driftBand R L z - driftBand R L 0) := by
    funext b
    simp only [omittedIncrement, driftBand, Pi.add_apply, Pi.sub_apply, add_zero]
    ring
  rw [he]
  refine (lpNorm_add_le (omittedIncrement_memLp D L 0 z) (by norm_num)).trans (add_le_add ?_
    (lpNorm_sub_le (driftBand_memLp D R L z) (by norm_num)))
  have hm : MemLp (omittedCellMap L U).toFun 8 (law D) := (omittedCellMap L U).memLp_comp _ id
  rw [← lpNorm_norm hm.aestronglyMeasurable]
  apply lpNorm_mono_real hm.norm
  intro b
  simpa only [omittedIncrement, add_zero, z, omittedCellMap] using
    norm_le_pi_norm ((omittedCellMap L U).toFun b) f


variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

theorem exists_omittedIncrement_bound {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {R t s : ℝ}, 1 ≤ R → 1 ≤ t → 1 ≤ s →
      1 + Real.log (2 + R) ≤ K * s ^ 2 → |Real.log (t / R)| ≤ K * Real.log (2 + s) →
      ∀ (k : ℕ), k ≤ ⌈t⌉₊ → ∀ (i : Axis) (x : Lattice),
      lpNorm (omittedIncrement R x (k • step i)) 8 (law D) ≤ C * Real.log (2 + s) := by
  let a := 1648 / S.beta
  have ha : 0 < a := div_pos (by norm_num) S.beta_pos
  obtain ⟨J, B, hJ, hB, hsc⟩ := exists_drift_scales hK ha
  obtain ⟨E, hE, htail⟩ := exists_omittedCell_lpNorm_bound S hS 8 (by decide) hJ ha
    (by norm_num; exact (div_le_iff₀ S.beta_pos).mp le_rfl)
  obtain ⟨A, hA, hband⟩ := exists_driftBand_bound S hS hB
  refine ⟨E + (A + A), by positivity, ?_⟩
  intro R t s hR ht hs hl h k hk i x
  let r := ⌈t⌉₊ + 4
  have hr : 0 < r := by dsimp only [r]; omega
  obtain ⟨m, hRL, hr₄, hrL, hlog, hratio, hj⟩ := hsc hR ht hs hl h
  have htail' := htail hr hs hr₄ hrL (by norm_num; exact hlog) hratio
  have hls := one_le_log_two_add_scale hs
  have hband' := hband hR hRL hls hj
  obtain ⟨f, hf⟩ := step_face k i hr (by dsimp only [r]; omega)
  rw [omittedIncrement_translate, ← hf, add_mul, add_mul]
  refine (increment_lpNorm_le f D R (2 ^ m)).trans
    (add_le_add (htail'.trans ?_) (add_le_add (hband' _) (hband' _)))
  exact mul_le_mul_of_nonneg_left
    ((pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs)).trans hls) hE.le


end
end SquareIce.FiniteCell.ShortInterval
